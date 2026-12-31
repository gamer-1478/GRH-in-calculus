#!/usr/bin/env python3
"""Lists names declared in more than one rewritten file. CLASH: one file imports the other, so Lean would reject it.
Reads text only; compiles nothing. usage (from the project folder): python3 -I check_names.py"""
import os,re,collections
R='rewrite/src';O='original/grh/src'
def decls(p):
    t=re.sub(r'/-.*?-/',lambda m:'\n'*m[0].count('\n'),open(p).read(),flags=re.S); ns=[];out=[]
    for i,l in enumerate(t.split('\n'),1):
        l=re.sub(r'--.*','',l)
        if m:=re.match(r'\s*(?:noncomputable |public )*(namespace|section)\b\s*(\S*)',l): ns.append((m[1],m[2]));continue
        if re.match(r'\s*end\b',l) and ns: ns.pop();continue
        m=re.match(r'\s*(?:@\[[^\]]*\]\s*)*((?:noncomputable |protected |private |scoped |nonrec )*)(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+(?!inductive)([^\s:({\[]+)',l)
        if m and 'private' not in m[1]:
            n=m[2]; out.append((n[7:] if n.startswith('_root_.') else '.'.join([b for a,b in ns if a=='namespace' and b]+[n]),i))
    return out
def imps(b,f):
    return [x.replace('.','/')+'.lean' for x in re.findall(r'^(?:public )?import (\S+)',open(f'{b}/{f}').read(),re.M)]
fs=[os.path.relpath(os.path.join(d,f),R) for d,_,x in os.walk(R) for f in x if f.endswith('.lean')]
D=collections.defaultdict(set)
for f in fs:
    for n,i in decls(f'{R}/{f}'): D[n].add((f,i))
def up(f,s=None):
    s=set() if s is None else s
    b=R if os.path.exists(f'{R}/{f}') else O
    for y in imps(b,f):
        if y not in s and os.path.exists(f'{O}/{y}'): s.add(y); up(y,s)
    return s
U={f:up(f) for f in fs}
for n,v in sorted(D.items()):
    F=sorted({f for f,_ in v})
    if len(F)>1:
        meet=any(a in U[b] or b in U[a] for a in F for b in F if a!=b)
        print('CLASH' if meet else 'both importable?',n,sorted(v))
