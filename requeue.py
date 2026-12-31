#!/usr/bin/env python3
"""Orders the unwritten files so shared definitions come first, and groups files of one topic.
Writes nothing unless --write. Every original import of a file is in the same or an earlier chunk.
Its "needs" lists only see direct imports: run check_needs.py --write on the result."""
import os,re,sys,collections
O='original/grh/src';R='rewrite/src'; CAP=3400; MAXF=9
F=sorted(os.path.relpath(os.path.join(d,f),O) for d,_,fs in os.walk(O) for f in fs if f.endswith('.lean'))
txt={f:open(f'{O}/{f}',encoding='utf8').read() for f in F}
M={f[:-5].replace('/','.'):f for f in F}
dep={f:[M[i] for i in re.findall(r'^(?:public )?import (\S+)',txt[f],flags=re.M) if i in M] for f in F}
n={f:txt[f].count('\n')+1 for f in F}
rev=collections.defaultdict(set)
for f in F:
    for g in dep[f]: rev[g].add(f)
def up(f):
    s=set();st=[f]
    while st:
        for y in rev[st.pop()]:
            if y not in s: s.add(y);st.append(y)
    return len(s)
U={f:up(f) for f in F}
done={f for f in F if os.path.exists(f'{R}/{f}')}
running=set(x.strip() for x in os.environ.get('RUNNING','').split() if x.strip())
left=[f for f in F if f not in done and f not in running]
placed=set(done|running); where={}; chunks=[]
topic=lambda f:'/'.join(f.split('/')[:2])
left=set(left)
while left:
    ready=lambda extra:[f for f in left if f not in extra and all(g in placed or g in extra for g in dep[f])]
    seed=max(ready([]),key=lambda f:(U[f],f)); c=[seed]; size=n[seed]
    while len(c)<MAXF:
        r=ready(c); same=[f for f in r if os.path.dirname(f)==os.path.dirname(seed)] or [f for f in r if topic(f)==topic(seed) and size<1500]
        same=[f for f in same if size+n[f]<=CAP and U[f]*4>=U[seed]] or [f for f in same if size+n[f]<=CAP and U[f]*4>=min(U[seed],160) and size<2000]
        if not same: break
        f=max(same,key=lambda f:(U[f],f)); c.append(f); size+=n[f]
    chunks.append(c); placed|=set(c); left-=set(c)
    for f in c: where[f]=len(chunks)
out=[]
for i,c in enumerate(chunks,1):
    dirs=sorted({os.path.dirname(f) for f in c}); needs=sorted({where[g] for f in c for g in dep[f] if g in where and where[g]!=i})
    rn=sorted({os.path.basename(g) for f in c for g in dep[f] if g in running})
    out.append(f"## [ ] Q{i:03}: {' + '.join(dirs)} ({len(c)} files, {sum(n[f] for f in c)} lines, below {max(U[f] for f in c)} files) — needs "+(', '.join(f'Q{x:03}' for x in needs) or 'nothing')+(f" and running {', '.join(rn)}" if rn else '')+'\n'+''.join(f'- src/{f}\n' for f in c)+'\n')
body=''.join(out)
if '--write' in sys.argv: open('QUEUE_new.md','w').write(body)
print(len(chunks),'chunks',sum(len(c) for c in chunks),'files; sizes',min(sum(n[f] for f in c) for c in chunks),max(sum(n[f] for f in c) for c in chunks)); print('\n'.join(l for l in body.split('\n') if l.startswith('##'))[:4200])
