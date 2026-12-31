#!/usr/bin/env python3
"""Why does a rewritten file overlap with its original? Reads text only; compiles nothing.
usage (from the project folder): python3 -I overlap/analyse.py [path prefix under src] [--decls]
Per file: identical = share of code lines also in the original; proofs = declarations present in both with a
proof or body of 3+ lines; same = those whose proof is (almost) unchanged (80%+ of lines); short = unchanged 1-2 line bodies.
A high "identical" with a low "same" means shared statements; a high "same" means copied proofs."""
import os,re,sys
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
    return dict(lines=len(ca),ident=100*sum(x in cb for x in ca)//max(1,len(ca)),proofs=n,same=same,short=short,samelines=sum(x for _,x in same))
if __name__=='__main__':
    ar=[x for x in sys.argv[1:] if not x.startswith('--')]; pre=ar[0] if ar else ''
    rows=[]
    for d,_,fs in os.walk(R):
        for f in fs:
            r=os.path.relpath(os.path.join(d,f),R)
            if f.endswith('.lean') and r.startswith(pre) and os.path.exists(f'{O}/{r}'): rows.append((r,analyse(r)))
    rows.sort(key=lambda t:-t[1]['ident'])
    print(f"{'file':58}{'lines':>6}{'ident':>7}{'proofs':>8}{'same':>6}{'same-lines':>12}{'short':>7}")
    for r,x in rows:
        print(f"{r:58}{x['lines']:6}{x['ident']:6}%{x['proofs']:8}{len(x['same']):6}{100*x['samelines']//max(1,x['lines']):11}%{len(x['short']):7}")
        if '--decls' in sys.argv and x['same']: print('      '+', '.join(f'{k}({n})' for k,n in x['same']))
