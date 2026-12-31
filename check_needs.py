#!/usr/bin/env python3
"""Checks the "needs" lists in QUEUE.md, following imports all the way down, also through files that are
already rewritten. Reads text only; compiles nothing.
usage (from the project folder): python3 -I check_needs.py [--write]
Without --write it lists missing needs, cycles between chunks and the chunks that are ready."""
import os,re,sys
O='original/grh/src'
F={os.path.relpath(os.path.join(d,f),O) for d,_,fs in os.walk(O) for f in fs if f.endswith('.lean')}
M={f[:-5].replace('/','.'):f for f in F}
dep={f:[M[i] for i in re.findall(r'^(?:public )?import (\S+)',open(f'{O}/{f}',encoding='utf8').read(),re.M) if i in M] for f in F}
memo={}
def up(f):
    if f not in memo:
        s=set()
        for y in dep[f]: s.add(y); s|=up(y)
        memo[f]=s
    return memo[f]
sys.setrecursionlimit(10000)
s=open('QUEUE.md',encoding='utf8').read()
stat={};need={};files={};where={}
for c in re.finditer(r'^## \[(.)\] ([QC]\w+)(.*)\n((?:(?!^#).*\n?)*)',s,re.M):
    q=c[2]; stat[q]=c[1]; need[q]=set(re.findall(r'\b[QC]\d+\w*',c[3].split('needs')[-1])) if 'needs' in c[3] else set()
    files[q]=[f for f in re.findall(r'src/(\S+\.lean)',c[4]) if f in F]
    if c[1]!='x':
        for f in files[q]: where[f]=q
full={q:need[q]|{where[x] for f in files[q] for x in up(f) if where.get(x,q)!=q} for q in stat if stat[q]!='x'}
def closure(q):
    seen=set();st=[q]
    while st:
        for y in full.get(st.pop(),()):
            if y not in seen: seen.add(y);st.append(y)
    return seen
clo={q:closure(q) for q in full}
cyc=sorted(q for q in full if q in clo[q])
# keep the lists short: drop a need that another need already implies
red={q:{x for x in v if x in need[q] or not any(x in clo.get(y,()) and y!=x and q not in clo.get(y,()) for y in v)} for q,v in full.items()}
bad={q:sorted(red[q]-need[q]) for q in full if red[q]-need[q]}
key=lambda q:(q[0],int(re.search(r'\d+',q)[0]),q)
print('chunks with missing needs:',len(bad)); print('in a cycle:',cyc)
print('ready:',[q for q in full if stat[q]==' ' and all(stat.get(x)=='x' for x in full[q])])
if '--write' in sys.argv:
    def fix(m):
        q=m[2]
        if q not in bad: return m[0]
        return f"{m[1]}{q}{m[3]}needs {', '.join(sorted(red[q],key=key))}{' — running' if m[0].endswith('— running') else ''}"
    s=re.sub(r'^(## \[[ ~]\] )(Q\w+)(.*?)needs .*$',fix,s,flags=re.M)
    open('QUEUE.md','w',encoding='utf8').write(s); print('QUEUE.md updated')
