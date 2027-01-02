#!/usr/bin/env python3
"""Why does a rewritten file overlap with its original? Reads text only; compiles nothing.
usage (from the project folder): python3 -I overlap/analyse.py [path prefix under src] [--decls]
Per file: identical = share of code lines also in the original; proofs = declarations present in both with a
proof or body of 3+ lines; same = those whose proof is (almost) unchanged (80%+ of lines); short = unchanged 1-2 line bodies.
A high "identical" with a low "same" means shared statements; a high "same" means copied proofs.
Token check (line breaks and spacing ignored, so re-wrapping a line does not hide a copy): for each declaration present
in both files whose proof or body has 40+ tokens, the similarity of the two token sequences (difflib ratio). tok-thm =
theorems and lemmas at 80%+, tok-def = definitions, instances and structures at 80%+. --decls lists them with their
similarity. --tokens-only prints one line per flagged declaration (file, kind, name, tokens, similarity)."""
import os,re,sys,difflib
R,O='rewrite/src','original/grh/src'
KW=r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)'
HEAD=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|protected|private|local|scoped|nonrec|unsafe|partial)\s+)*('+KW+r')\b\s*([^\s:({\[]*)')
TOK=re.compile(r"\w[\w'.!?]*|[^\s\w]")
THM=('theorem','lemma')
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
def decls(ls,kinds=None,toks=None):
    out={};cur=None;buf=[];kind=None
    def flush():
        if cur:
            st,pr=split('\n'.join(buf)); L=lambda t:[x for x in map(norm,t.split('\n')) if x and x not in(':=',':= by','by','where')]
            out.setdefault(cur,(L(st),L(pr)))
            if kinds is not None: kinds.setdefault(cur,kind)
            if toks is not None: toks.setdefault(cur,TOK.findall(pr))
    for l in ls:
        m=HEAD.match(l)
        if m: flush();kind=m[1];cur=m[2] or None;buf=[l]
        elif cur and (l[:1] in(' ','','\t','|','·')): buf.append(l)
        elif cur and re.match(r'(end|namespace|section|open|variable|set_option|attribute|universe|include|omit|@\[)',l): flush();cur=None;buf=[]
        elif cur: buf.append(l)
    flush(); return out
code=lambda ls:[x for x in map(norm,ls) if len(x)>12 and not x.startswith('import')]
def analyse(r):
    a,b=clean(f'{R}/{r}'),clean(f'{O}/{r}'); ca,cb=code(a),set(code(b))
    KA,TA,TB={},{},{}
    A,B=decls(a,KA,TA),decls(b,None,TB); same=[];short=[];n=0
    tthm=[];tdef=[]
    for k,t in TA.items():
        if k not in TB or len(t)<40: continue
        sim=difflib.SequenceMatcher(None,t,TB[k],autojunk=False).ratio()
        if sim>=.8: (tthm if KA[k] in THM else tdef).append((k,len(t),round(100*sim)))
    for k,(s,p) in A.items():
        if k not in B or not p: continue
        q=B[k][1]
        if len(p)>=3:
            n+=1; h=sum(x in set(q) for x in p)/len(p)
            if h>=.8: same.append((k,len(p)))
        elif p==q: short.append(k)
    return dict(lines=len(ca),ident=100*sum(x in cb for x in ca)//max(1,len(ca)),proofs=n,same=same,short=short,samelines=sum(x for _,x in same),tthm=tthm,tdef=tdef)
if __name__=='__main__':
    ar=[x for x in sys.argv[1:] if not x.startswith('--')]; pre=ar[0] if ar else ''
    rows=[]
    for d,_,fs in os.walk(R):
        for f in fs:
            r=os.path.relpath(os.path.join(d,f),R)
            if f.endswith('.lean') and r.startswith(pre) and os.path.exists(f'{O}/{r}'): rows.append((r,analyse(r)))
    rows.sort(key=lambda t:-t[1]['ident'])
    if '--tokens-only' in sys.argv:
        for r,x in rows:
            for kd,L in (('thm',x['tthm']),('def',x['tdef'])):
                for k,n,p in L: print(f"{r}\t{kd}\t{k}\t{n}\t{p}%")
        sys.exit()
    print(f"{'file':58}{'lines':>6}{'ident':>7}{'proofs':>8}{'same':>6}{'same-lines':>12}{'short':>7}{'tok-thm':>9}{'tok-def':>9}")
    for r,x in rows:
        print(f"{r:58}{x['lines']:6}{x['ident']:6}%{x['proofs']:8}{len(x['same']):6}{100*x['samelines']//max(1,x['lines']):11}%{len(x['short']):7}{len(x['tthm']):9}{len(x['tdef']):9}")
        if '--decls' in sys.argv:
            if x['same']: print('      same lines: '+', '.join(f'{k}({n})' for k,n in x['same']))
            if x['tthm']: print('      same tokens, proofs: '+', '.join(f'{k}({n} tok, {p}%)' for k,n,p in x['tthm']))
            if x['tdef']: print('      same tokens, definitions: '+', '.join(f'{k}({n} tok, {p}%)' for k,n,p in x['tdef']))
    T=sum(len(x['tthm']) for _,x in rows); D=sum(len(x['tdef']) for _,x in rows)
    print(f"token check: {T} proofs in {sum(1 for _,x in rows if x['tthm'])} files, {D} definitions in {sum(1 for _,x in rows if x['tdef'])} files at 80%+ similarity (40+ tokens)")
