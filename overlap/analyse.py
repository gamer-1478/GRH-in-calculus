#!/usr/bin/env python3
"""Why does a rewritten file overlap with its original? Reads text only; compiles nothing.
usage (from the project folder): python3 -I overlap/analyse.py [path prefix under src] [--decls]
Per file: identical = share of code lines also in the original; proofs = declarations present in both with a
proof or body of 3+ lines; same = those whose proof is (almost) unchanged (80%+ of lines); short = unchanged 1-2 line bodies.
A high "identical" with a low "same" means shared statements; a high "same" means copied proofs.
Lines can be re-wrapped, so proofs are also compared word by word (tokens, line breaks ignored):
near = theorem/lemma proofs of 40+ tokens at least 80% similar to a proof in the original file (a renamed copy counts too);
missed = those of them that "same" does not show; defs = the same test for definitions, structures and instances, which
are often kept on purpose. --decls lists them as name(tokens, similarity), with "= old name" for a renamed one."""
import os,re,sys
from collections import Counter
from difflib import SequenceMatcher
R,O='rewrite/src','original/grh/src'
KW=r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)'
HEAD=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|protected|private|local|scoped|nonrec|unsafe|partial)\s+)*'+KW+r'\b\s*([^\s:({\[]*)')
norm=lambda l:re.sub(r'\s+',' ',l.strip())
def clean(p):
    s=re.sub(r'/-.*?-/','',open(p,encoding='utf8').read(),flags=re.S)
    return [re.sub(r'--.*','',l).rstrip() for l in s.split('\n')]
def split(txt):
    d=0
    for i,c in enumerate(txt):
        if c in '([{⟨': d+=1
        elif c in ')]}⟩': d-=1
        elif d<=0 and (txt.startswith(':=',i) or re.match(r'\bwhere\b',txt[i:]) and not txt[i-1].isalnum()): return txt[:i],txt[i:]
    return txt,''
def decls(ls):
    out={};cur=None;buf=[]
    def flush():
        if cur:
            st,pr=split('\n'.join(buf)); L=lambda t:[x for x in map(norm,t.split('\n')) if x and x not in(':=',':= by','by','where')]
            out.setdefault(cur,(L(st),L(pr)))
    for l in ls:
        m=HEAD.match(l)
        if m: flush();cur=m[1] or None;buf=[l]
        elif cur and (l[:1] in(' ','','\t','|','·')): buf.append(l)
        elif cur and re.match(r'(end|namespace|section|open|variable|set_option|attribute|universe|include|omit|@\[)',l): flush();cur=None;buf=[]
        elif cur: buf.append(l)
    flush(); return out
TOK=re.compile(r"[^\W\d][\w.'!?]*|\d+|:=|=>|<;>|[^\s\w]")
MINTOK,MINSIM=40,.8
def units(ls):
    """Every declaration, repeated names included: (kind, name, tokens of its proof or body)."""
    out=[];cur=None;buf=[]
    def flush():
        if cur:
            t=TOK.findall(split('\n'.join(buf))[1])
            while t and t[0] in(':=','by','where'): t.pop(0)
            out.append((*cur,t))
    for l in ls:
        m=HEAD.match(l)
        if m:
            flush(); k=re.search(r'\b'+KW+r'\b',l[:m.start(1)])[0]
            cur=('proof' if k in('theorem','lemma') else 'def',m[1] or '(unnamed)'); buf=[l]
        elif cur and re.match(r'(end|namespace|section|open|variable|set_option|attribute|universe|include|omit|@\[)',l): flush();cur=None;buf=[]
        elif cur: buf.append(l)
    flush(); return out
def similarity(x,y):
    """Share of tokens in common and in the same order; 0 as soon as MINSIM is out of reach."""
    n=len(x)+len(y)
    if 2*min(len(x),len(y))<MINSIM*n or 2*sum((Counter(x)&Counter(y)).values())<MINSIM*n: return 0
    return SequenceMatcher(None,x,y,autojunk=False).ratio()
def near(a,b):
    """Proofs and definitions of a that are near-copies of one in b: (kind, name, tokens, similarity, old name or '')."""
    A,B=units(a),units(b); last=lambda k:k.split('.')[-1]; out=[]
    for kind,k,x in A:
        if len(x)<MINTOK: continue
        C=[(k2,y) for kd,k2,y in B if kd==kind]
        for pool in ([c for c in C if last(c[0])==last(k)],[c for c in C if last(c[0])!=last(k)]):
            q,k2=max(((similarity(x,y),k2) for k2,y in pool),default=(0,''))
            if q>=MINSIM: out.append((kind,k,len(x),q,'' if last(k2)==last(k) else k2)); break
    return out
code=lambda ls:[x for x in map(norm,ls) if len(x)>12 and not x.startswith('import')]
def analyse(r):
    a,b=clean(f'{R}/{r}'),clean(f'{O}/{r}'); ca,cb=code(a),set(code(b))
    A,B=decls(a),decls(b); same=[];short=[];n=0
    for k,(s,p) in A.items():
        if k not in B or not p: continue
        q=B[k][1]
        if len(p)>=3:
            n+=1; h=sum(x in set(q) for x in p)/len(p)
            if h>=.8: same.append((k,len(p)))
        elif p==q: short.append(k)
    nr=near(a,b); copied={k for k,_ in same}
    return dict(near=[x for x in nr if x[0]=='proof'],defs=[x for x in nr if x[0]=='def'],missed=[x for x in nr if x[0]=='proof' and x[1] not in copied],lines=len(ca),ident=100*sum(x in cb for x in ca)//max(1,len(ca)),proofs=n,same=same,short=short,samelines=sum(x for _,x in same))
if __name__=='__main__':
    ar=[x for x in sys.argv[1:] if not x.startswith('--')]; pre=ar[0] if ar else ''
    rows=[]
    for d,_,fs in os.walk(R):
        for f in fs:
            r=os.path.relpath(os.path.join(d,f),R)
            if f.endswith('.lean') and r.startswith(pre) and os.path.exists(f'{O}/{r}'): rows.append((r,analyse(r)))
    rows.sort(key=lambda t:-t[1]['ident'])
    print(f"{'file':58}{'lines':>6}{'ident':>7}{'proofs':>8}{'same':>6}{'same-lines':>12}{'short':>7}{'near':>6}{'missed':>8}{'defs':>6}")
    for r,x in rows:
        print(f"{r:58}{x['lines']:6}{x['ident']:6}%{x['proofs']:8}{len(x['same']):6}{100*x['samelines']//max(1,x['lines']):11}%{len(x['short']):7}{len(x['near']):6}{len(x['missed']):8}{len(x['defs']):6}")
        if '--decls' in sys.argv and x['same']: print('      '+', '.join(f'{k}({n})' for k,n in x['same']))
        if '--decls' in sys.argv:
            for w,t in (('near','near-copied proofs: '),('defs','near-copied definitions: ')):
                if x[w]: print('      '+t+', '.join(f"{k}({n}, {100*q:.0f}%{' = '+o if o else ''})" for _,k,n,q,o in x[w]))
    T=lambda w:(sum(len(x[w]) for _,x in rows),sum(bool(x[w]) for _,x in rows))
    print('\ntotal: %d near-copied proofs in %d files, of which "same" misses %d in %d files; %d near-copied definitions in %d files'%(*T('near'),*T('missed'),*T('defs')))
