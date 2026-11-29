"""Emit checked-replay data for the exceptional Kneser center domains."""
from collections import deque
from pathlib import Path
import argparse

T=[a for a in range(256) if a.bit_count()==3 and a!=7]
N={a:[b for b in T if not a&b] for a in T}

def certificate(pairs, fixed):
    root=[0]*256
    for a in T: root[a]=255^a
    for p in pairs: root[248^p] &= 255^p
    for a,v in fixed: root[a] = 1<<v
    stack=[root]
    history=[]
    def emit(op,*args):
        history.append((op,args))
        if op=='close':
            assert stack[0][args[0]]==0
            stack.pop(0)
        elif op=='narrow':
            a,b=args
            assert not a&b and not stack[0][a]&b
            stack[0][b] &= a
        elif op=='branch':
            a,i=args
            dupe=stack[0].copy()
            assert stack[0][a] & (1<<i)
            dupe[a] ^= 1<<i
            stack[0][a]=1<<i
            stack.insert(1,dupe)
    def go():
        domains=stack[0]
        q=deque(T)
        while q:
            a=q.popleft()
            da=domains[a]
            if not da:
                emit('close',a)
                return
            if da.bit_count()>2: continue
            for b in N[a]:
                if not da&b and domains[b]&a != domains[b]:
                    emit('narrow',a,b)
                    if not domains[b]:
                        emit('close',b)
                        return
                    q.append(b)
        a=min((a for a in T if domains[a].bit_count()>1),
              key=lambda a:domains[a].bit_count(),default=None)
        if a is None:
            raise ValueError('satisfying model found')
        remaining=domains[a]
        while remaining.bit_count()>1:
            low=remaining&-remaining
            emit('branch',a,low.bit_length()-1)
            go()
            remaining^=low
        go()
    start=root.copy()
    go()
    assert not stack
    return start,history

def lean_array(row):
    return str(int.from_bytes(bytes(row),'little'))

def lean_stack(st):
    return '[\n'+',\n'.join(map(lean_array, st))+'\n]'

def write(profile,pairs,chunk,limit,labels):
    fixed = list(zip([224,208,200 if profile=='triangle' else 176], map(int,labels)))
    root,h=certificate(pairs,fixed)
    print(profile,len(h),flush=True)
    f=Path(__file__).resolve().parent / ('Kneser231319'+profile.title()+labels+'Packed.lean')
    s=['import Core','open Kneser231319Search.Packed',
       'namespace Kneser231319Search.Packed.'+profile.title()+labels]
    current=[root]
    def snapshot(k):
        s.append(f'def state{k} : Stack := {lean_stack(current)}')
    snapshot(0)
    for idx,i in enumerate(range(0,len(h),chunk)):
        if limit and idx>=limit: break
        action=h[i:i+chunk]
        s.append(f'def trace{idx} : List Step := [\n'+
                 ',\n'.join('.'+op+' '+' '.join(map(str,p)) for op,p in action)+'\n]')
        for op,args in action:
            if op=='close':
                assert current[0][args[0]]==0
                current.pop(0)
            elif op=='narrow':
                a,b=args
                assert not a&b and not current[0][a]&b
                current[0][b]&=a
            elif op=='branch':
                a,b=args
                r=current[0].copy()
                r[a]^=1<<b
                current[0][a]=1<<b
                current.insert(1,r)
        snapshot(idx+1)
        s.extend(['set_option maxHeartbeats 0 in','set_option maxRecDepth 16000 in',
                  f'theorem chunk{idx} : replay trace{idx} state{idx} = some state{idx+1} := by decide +kernel'])
    if not limit:
        s.append("theorem noFit {f : Nat → Nat} (hc : Kneser231319Search.Compatible f) "
                 "(hb : Kneser231319Search.Bounded f) (h : ∃ s ∈ state0, Fits f s) : False := by")
        for k in range(idx+1):
            s.append(f"  have h{k} := replay_sound hc hb trace{k} chunk{k} "+('h' if k == 0 else f'h{k-1}'))
        s.append(f"  simp [state{idx+1}] at h{idx}")
        s.append("#print axioms noFit")
    s.append('end Kneser231319Search.Packed.'+profile.title()+labels)
    f.write_text('\n\n'.join(s)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('profile',choices=['triangle','star'])
    p.add_argument('--chunk',type=int,default=64)
    p.add_argument('--limit',type=int,default=0)
    p.add_argument('--labels',default='001')
    a=p.parse_args()
    write(a.profile,[24,40,48] if a.profile=='triangle' else [24,40,72],a.chunk,a.limit,a.labels)
