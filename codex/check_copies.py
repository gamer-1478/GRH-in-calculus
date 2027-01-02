import os,re,sys
R='rewrite/src';O='original/grh/src'
def norm(l): return re.sub(r'\s+',' ',l.strip())
def body(p):
    s=re.sub(r'/-.*?-/','',open(p,encoding='utf8').read(),flags=re.S)
    return [x for x in (norm(re.sub(r'--.*','',l)) for l in s.split('\n')) if len(x)>12 and not x.startswith('import')]
pre=sys.argv[1]
for d,_,fs in os.walk(R):
    for f in sorted(fs):
        p=os.path.join(d,f); r=os.path.relpath(p,R)
        if f.endswith('.lean') and r.startswith(pre) and not os.path.exists(os.path.join(O,r)): print(f"{r:52} new file, no original; paper {'ok' if os.path.exists(p[:-5]+'_paper.md') else 'MISSING'}")
        elif f.endswith('.lean') and r.startswith(pre):
            a=body(p); o=set(body(os.path.join(O,r))); 
            print(f"{r:52} {len(a):4}L copied-lines {100*sum(x in o for x in a)//max(1,len(a)):3}% paper {'ok' if os.path.exists(p[:-5]+'_paper.md') else 'MISSING'}")
# import cycles, new file else original
def path(m):
    for b in (R,O):
        q=f"{b}/{m.replace('.','/')}.lean"
        if os.path.exists(q): return q
G={};st={}
def go(m,stack):
    st[m]=1
    q=path(m)
    for i in (re.findall(r'^(?:public )?import (\S+)',open(q,encoding='utf8').read(),flags=re.M) if q else []):
        if not re.match(r'(New|Lib|Statements|Main)\b',i): continue
        if path(i) is None: print('MISSING MODULE',m,'->',i); continue
        if st.get(i)==1: print('CYCLE',' -> '.join(stack[stack.index(i):]+[i]))
        elif i not in st: go(i,stack+[i])
    st[m]=2
sys.setrecursionlimit(9999)
for d,_,fs in os.walk(R):
    for f in fs:
        if f.endswith('.lean'):
            m=os.path.relpath(os.path.join(d,f),R)[:-5].replace('/','.')
            if m not in st: go(m,[m])
