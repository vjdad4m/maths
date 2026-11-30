"""Generate candidate integer certificates for the weighted union-closed problem.

A floating-point LP proposes rows of nonnegative integer multipliers. Python
integer arithmetic checks every resulting leaf. A separate Lean replay is
required for the final theorem. No network access is needed.
"""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations
import json
from math import comb
from pathlib import Path
from time import monotonic

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack, coo_matrix


@cache
def shapes(n, k, floor=0):
    if n == 0:
        return ((),) if k == 0 else ()
    if not 0 <= k <= n:
        return ()
    return tuple(((c,l),)+tail
        for c in range(1,n+1) for l in range(n-c+1)
        if 10*c+l >= floor
        for tail in shapes(n-c-l,k-(c==1),10*c+l))


class Board:
    def __init__(self, n, shape, mode):
        self.n=n
        self.shape=shape
        self.mode=mode
        self.top=(1<<n)-1
        i=0
        self.blocks=[]
        for c,l in shape:
            self.blocks.append((tuple(range(i,i+c)),tuple(range(i+c,i+c+l))))
            i+=c+l
        masks=[(sum(1<<x for x in a),sum(1<<x for x in a+b)) for a,b in self.blocks]
        self.known={self.top}|{self.top^c for c,_ in masks if c.bit_count()==1}
        self.B=[a for a in range(self.top+1) if a==0 or (a.bit_count()>=3 and
            all(not((self.top^a)&b) or ((self.top^a)&c)==c for c,b in masks))]
        self.ids={a:i for i,a in enumerate(self.B)}
        self.V=len(self.B)
        self.rank=[a.bit_count() for a in self.B]
        self.X=np.asarray(self.B,dtype=np.int32)
        i,j=np.tril_indices(self.V,k=-1)
        joined=self.X[i]|self.X[j]
        sel=(joined!=self.X[i])&(joined!=self.X[j])
        self.i,self.j=i[sel],j[sel]
        ids=np.full(self.top+1,-1,dtype=np.int32)
        ids[self.X]=np.arange(self.V,dtype=np.int32)
        self.k=ids[joined[sel]]
        assert np.all(self.k>=0), "admissible slots must be union-closed"
        J=len(self.i); seq=np.arange(J,dtype=np.int32)
        self.union=coo_matrix((np.tile(np.array([1,1,-1],dtype=np.int32),J).reshape(J,3).T.flatten(),
            (np.tile(seq,3),np.r_[self.i,self.j,self.k])),shape=(J,self.V+1)).tocsr()
        r=np.array(self.rank,dtype=np.int64)
        sc=np.where(((self.X[None,:]>>np.arange(n)[:,None])&1)==1,r[None,:],-r[None,:]-1)
        self.scores=csr_matrix(np.c_[sc,-np.ones(n,dtype=np.int64)])
        self.eye=tuple(range(n))
        self.perm=[]
        def add(pairs):
            p=list(self.eye)
            for a,b in pairs:
                p[a],p[b]=p[b],p[a]
            self.perm.append(tuple(p))
        for a,b in self.blocks:
            for part in (a,b):
                for x,y in combinations(part,2):
                    add([(x,y)])
        for q,p in combinations(range(len(shape)),2):
            if shape[q]==shape[p]:
                a,b=self.blocks[q]
                c,d=self.blocks[p]
                add(zip(a+b,c+d))
        self.perm_masks=np.zeros((len(self.perm),self.top+1),dtype=np.int32)
        perm=np.asarray(self.perm,dtype=np.int32)
        for a in range(1,self.top+1):
            if len(self.perm):
                t=a&-a
                self.perm_masks[:,a]=self.perm_masks[:,a-t]|(1<<perm[:,t.bit_length()-1])
        self.cliques=[]
        self.clique_ids={}
        self.proper=[]
        if self.mode in ("clique","dense","guarded","credit","conditioned","overlap"):
            for a in self.B:
                p=(a-1)&a if a else 0
                layer=[]
                while p:
                    if p in self.ids:
                        layer.append((self.ids[p],a^p))
                    p=(p-1)&a
                self.proper.append(layer)
        self.ekr=[]
        if mode in ('dense','guarded','credit','conditioned','overlap'):
            for u,layer in enumerate(self.proper):
                size=self.rank[u]
                for r in range(2,size//2+1):
                    C=[a for a,d in layer if d.bit_count()==r]
                    cap=comb(size-1,r-1)
                    if len(C)>cap:self.ekr.append((u,r,cap,C))
        self.guards=[]
        if mode in ('guarded','credit','conditioned','overlap'):
            for k,t in enumerate(self.B):
                if self.rank[k]!=3:continue
                pts=[i for i in range(n) if t>>i&1]
                for z in pts:
                    i,j=[q for q in pts if q!=z]
                    others=(1<<i)|(1<<j)
                    C=[a for a,u in enumerate(self.B) if u>>z&1 and not u&others]
                    self.guards.append((k,i,j,z,C))
        self.credits=[]
        if mode in ('credit','conditioned','overlap'):
            for k,t in enumerate(self.B):
                if self.rank[k]!=3:continue
                pts=[i for i in range(n) if t>>i&1]
                C=[(a,1-self.rank[a]) for a,u in enumerate(self.B) if not u&t and self.rank[a]>1]
                self.credits.append((k,*pts,C))
        self.forced=[]
        if mode in ('conditioned','overlap'):
            self.forced=[(t,i,j,k) for t,i,j,k,_ in self.credits]
        row,col,val=[],[],[]
        for i,(u,r,cap,C) in enumerate(self.ekr):
            row.extend([i]*(len(C)+1))
            col.extend([u,*C])
            val.extend([cap-len(C),*[1]*len(C)])
        for d,(t,i,j,z,C) in enumerate(self.guards,len(self.ekr)):
            row.extend([d]*(len(C)+1))
            col.extend([t,*C])
            val.extend([1,*[-1]*len(C)])
        for d,(t,i,j,k,C) in enumerate(self.credits,len(self.ekr)+len(self.guards)):
            row.extend([d]*(len(C)+1))
            col.extend([t,*(a for a,_ in C)])
            val.extend([3,*(w for _,w in C)])
        for d,(t,i,j,k) in enumerate(self.forced,len(self.ekr)+len(self.guards)+len(self.credits)):
            T=self.B[t]
            row.extend([d]*self.V)
            col.extend(range(self.V))
            v=(-sc[i]-sc[j]-sc[k]-np.where((self.X&T)==0,np.maximum(np.asarray(self.rank,dtype=np.int64)-1,0),0)).tolist()
            val.extend(v)
        self.overlap_index=None
        self.overlap_bonus_index=None
        if mode=='overlap':
            if n!=11 or 7 not in self.ids or 25 not in self.ids or any(
                    2047^(1<<j) not in self.known for j in range(11)):
                raise ValueError('the overlap bound is an eleven-bit normalized row')
            self.overlap_index=len(self.ekr)+len(self.guards)+len(self.credits)+len(self.forced)
            row.extend([self.overlap_index]*self.V)
            col.extend(range(self.V))
            val.extend((-sc[:5].sum(axis=0)-np.where(((self.X&31)==0)&(self.X!=2016),
                4*np.asarray(self.rank,dtype=np.int64),0)).tolist())
            self.overlap_bonus_index=self.overlap_index+1
            row.extend([self.overlap_bonus_index]*self.V)
            col.extend(range(self.V))
            r=np.asarray(self.rank,dtype=np.int64)
            val.extend((-sc[:5].sum(axis=0)-np.where(((self.X&31)==0)&(self.X!=2016),
                4*r+np.where(r==5,10,0),0)).tolist())
        extraN=2*int(self.overlap_index is not None)
        self.ekr_matrix=coo_matrix((np.array(val,dtype=np.int64),(row,col)),
            shape=(len(self.ekr)+len(self.guards)+len(self.credits)+len(self.forced)+extraN,self.V+1)).tocsr()
        self.ekr_rhs=np.asarray([r for _,_,r,_ in self.ekr]+[0]*(len(self.guards)+len(self.credits)+len(self.forced))+([0,-82] if extraN else []),dtype=np.int64)

    def separate_cliques(self, x, active):
        candidates={}
        for u, layer in enumerate(self.proper):
            xu=x[u]
            if xu>.999999:
                continue
            choices=[(x[a]-xu,a,neg) for a,neg in layer if x[a]>xu+1e-7]
            if len(choices)<3:
                continue
            for order in (sorted(choices,reverse=True),
                sorted(choices,key=lambda t:(t[0]/t[2].bit_count(),t[0]),reverse=True)):
                for seed in (None,*order[:2]):
                    used,score,inc=0,0.,[]
                    if seed:
                        score,a,used=seed
                        inc.append(a)
                    for w,a,neg in order:
                        if not used&neg:
                            used|=neg
                            score+=w
                            inc.append(a)
                    if len(inc)>2 and score+xu>1.+1.e-7:
                        key=u,tuple(sorted(inc))
                        if self.clique_ids.get(key,-1) not in active:
                            candidates[key]=max(candidates.get(key,0.),score+xu-1)
        for key,_ in sorted(candidates.items(),key=lambda t:t[1],reverse=True)[:2000]:
            if key not in self.clique_ids:
                self.clique_ids[key]=len(self.cliques)
                self.cliques.append(key)
            active.add(self.clique_ids[key])

    def clique_matrix(self, active):
        row,col,val=[],[],[]
        for j,q in enumerate(active):
            u,inc=self.cliques[q]
            row.extend([j]*(len(inc)+1))
            col.extend([u,*inc])
            val.extend([1-len(inc),*[1]*len(inc)])
        return coo_matrix((np.array(val,dtype=np.int64),(row,col)),shape=(len(active),self.V+1)).tocsr()

    def exact_margin(self, rows, fixed):
        """Check legality and the certificate using unbounded integer arithmetic."""
        co=Counter()
        score=Counter()
        rhs=0
        for w,kind,*p in rows:
            assert type(w)==int and w>0
            if kind=='score':
                q,=p; assert 0<=q<self.n
                score[q]+=w
                rhs-=w
            elif kind=='union':
                a,b=p; assert a in self.ids and b in self.ids
                co[a]+=w; co[b]+=w; co[a|b]-=w
                rhs+=w
            elif kind=='clique':
                u,C=p
                assert len(set(C))==len(C) and len(C)>=3
                assert all(a in self.ids for a in C) and u in self.ids
                assert all(a|b==u for a,b in combinations(C,2))
                for a in C: co[a]+=w
                co[u]-=w*(len(C)-1)
                rhs+=w
            elif kind=='ekr':
                u,r,C=p
                assert len(set(C))==len(C) and u in self.ids and all(a in self.ids for a in C)
                size=u.bit_count()
                assert 1<=r<=size//2
                assert all(a|u==u and a.bit_count()+r==size for a in C)
                cap=comb(size-1,r-1)
                for a in C:co[a]+=w
                co[u]-=w*(len(C)-cap)
                rhs+=w*cap
            elif kind=='guard':
                i,j,z=p
                assert len({i,j,z})==3 and all(0<=q<self.n for q in (i,j,z))
                co[(1<<i)|(1<<j)|(1<<z)]+=w
                others=(1<<i)|(1<<j)
                for a in self.B:
                    if a>>z&1 and not a&others:co[a]-=w
            elif kind=='credit':
                i,j,k=p
                assert len({i,j,k})==3 and all(0<=q<self.n for q in (i,j,k))
                T=(1<<i)|(1<<j)|(1<<k)
                co[T]+=3*w
                for b in self.B:
                    if not b&T:co[b]-=w*max(0,b.bit_count()-1)
            elif kind=='triple':
                i,j,k=p
                assert len({i,j,k})==3 and all(0<=q<self.n for q in (i,j,k))
                T=(1<<i)|(1<<j)|(1<<k)
                assert T in self.known or fixed.get(T) is True
                for b in self.B:
                    rb=b.bit_count()
                    signed=(2*rb+1)*(b&T).bit_count()-3*(rb+1)
                    co[b]-=w*(signed+(max(0,rb-1) if not b&T else 0))
            elif kind in ('overlap5','overlapBonus'):
                assert self.n==11 and not p
                assert all(a in self.known or fixed.get(a) is True
                    for a in (7,25,2046,2045,2043,2039,2031))
                assert all(2047^(1<<j) in self.known for j in range(11))
                for b in self.B:
                    rb=b.bit_count()
                    signed=(2*rb+1)*(b&31).bit_count()-5*(rb+1)
                    bonus=10 if kind=='overlapBonus' and rb==5 else 0
                    co[b]-=w*(signed+(4*rb+bonus if not b&31 and b!=2016 else 0))
                if kind=='overlapBonus':rhs-=82*w
            elif kind=='known':
                a,=p
                assert a in self.known
                co[a]-=w; rhs-=w
            elif kind=='fixed':
                a,v=p
                assert fixed.get(a) is not None and fixed[a]==v
                co[a]+=(-w if v else w)
                rhs-=w if v else 0
            else:
                raise ValueError(kind)
        out=sum(min(0,co[a]+sum(w*(r if a>>q&1 else -r-1) for q,w in score.items()))
            for a,r in zip(self.B,self.rank))
        return out-rhs

    def closure_conflict(self,present,absent):
        """Find a short exact certificate if forced joins reach a fixed zero."""
        if not absent:return None
        seen={a:None for a in present}
        active=sorted(present)
        for j,b in enumerate(active):
            for i in range(j):
                a=active[i]
                u=a|b
                if u in seen:continue
                seen[u]=(a,b)
                if u in absent:
                    terms=Counter()
                    def need(t):
                        parents=seen[t]
                        if parents is None:
                            terms[('known',t) if t in self.known else ('fixed',t,True)]+=1
                        else:
                            a,b=parents
                            terms[('union',a,b)]+=1
                            need(a)
                            need(b)
                    need(u)
                    terms[('fixed',u,False)]+=1
                    return [(v,*k) for k,v in terms.items()]
                active.append(u)
        return None

    def solve(self, fixed, prior, opt, ipm, rounds):
        present=self.known|{a for a in fixed if fixed[a]}
        absent={a for a in fixed if not fixed[a]}
        assert not present&absent
        conflict=self.closure_conflict(present,absent)
        if conflict:
            gap=self.exact_margin(conflict,fixed)
            assert gap>0
            return conflict,prior,f'closure conflict: margin={gap} rows={len(conflict)}'
        lo=np.zeros(self.V+1);hi=np.ones(self.V+1)
        lo[-1],hi[-1]=-np.inf,np.inf
        for a in present:lo[self.ids[a]]=1
        for a in absent:hi[self.ids[a]]=0
        bounds=np.c_[lo,hi]
        C=np.r_[np.zeros(self.V),1.]
        union_cut=np.zeros(len(self.i),dtype=bool)
        ids0,clq0,dense0=prior
        union_cut[ids0]=True
        yes=np.array([a in present for a in self.B])
        no=np.array([a in absent for a in self.B])
        union_cut|=(yes[self.i]&yes[self.j])|((yes[self.i]|yes[self.j])&no[self.k])
        cliques=set(clq0)
        dense=np.zeros(self.ekr_matrix.shape[0],dtype=bool)
        dense[dense0]=True
        base_rows=len(self.ekr)+len(self.guards)+len(self.credits)
        admissible=np.r_[np.ones(base_rows,dtype=bool),[yes[t] for t,_,_,_ in self.forced]].astype(bool)
        if self.overlap_index is not None:
            available=all(a in present for a in (7,25))
            admissible=np.r_[admissible,available,available]
        dense &= admissible
        last=None
        for _ in range(rounds):
            ids=np.flatnonzero(union_cut)
            clq=sorted(cliques)
            parts=[self.scores,self.union[ids]]
            if clq: parts.append(self.clique_matrix(clq))
            eids=np.flatnonzero(dense)
            if len(eids):parts.append(self.ekr_matrix[eids])
            A=vstack(parts,format='csr')
            b=np.r_[-np.ones(self.n,dtype=np.int64),np.ones(len(ids)+len(clq),dtype=np.int64),self.ekr_rhs[eids]]
            lp=linprog(C,A_ub=A,b_ub=b,bounds=bounds,method='highs',options={'time_limit':opt})
            if not lp.success and lp.status==1 and ipm:
                lp=linprog(C,A_ub=A,b_ub=b,bounds=bounds,method='highs-ipm',
                    options={'time_limit':ipm})
            if not lp.success:
                return last,(ids,clq,eids),lp.message
            x=lp.x[:-1]
            last=x
            if lp.fun>1e-7:
                vals=-lp.ineqlin.marginals
                for scale in (100,1000,10000,1000000,100000000):
                    ws=[round(scale*max(0,float(w))) for w in vals]
                    rows=[(w,'score',i) for i,w in enumerate(ws[:self.n]) if w]
                    for p,w in zip(ids,ws[self.n:self.n+len(ids)]):
                        if w: rows.append((w,'union',self.B[self.i[p]],self.B[self.j[p]]))
                    for p,w in zip(clq,ws[self.n+len(ids):self.n+len(ids)+len(clq)]):
                        if w:
                            u,inc=self.cliques[p]
                            rows.append((w,'clique',self.B[u],[self.B[a] for a in inc]))
                    for q,w in zip(eids,ws[self.n+len(ids)+len(clq):]):
                        if w:
                            if q<len(self.ekr):
                                u,r,_,C=self.ekr[q]
                                rows.append((w,'ekr',self.B[u],r,sorted(self.B[a] for a in C)))
                            elif q<len(self.ekr)+len(self.guards):
                                _,i,j,z,_=self.guards[q-len(self.ekr)]
                                rows.append((w,'guard',i,j,z))
                            elif q<base_rows:
                                _,i,j,k,_=self.credits[q-len(self.ekr)-len(self.guards)]
                                rows.append((w,'credit',i,j,k))
                            elif q==self.overlap_index:
                                rows.append((w,'overlap5'))
                            elif q==self.overlap_bonus_index:
                                rows.append((w,'overlapBonus'))
                            else:
                                _,i,j,k=self.forced[q-base_rows]
                                rows.append((w,'triple',i,j,k))
                    for a in sorted(present|absent):
                        q=self.ids[a];v=a in present
                        w=round(scale*(lp.lower.marginals[q] if v else -lp.upper.marginals[q]))
                        if w>0: rows.append((w,'known',a) if a in self.known else (w,'fixed',a,v))
                    gap=self.exact_margin(rows,fixed)
                    if gap>0:
                        return rows,(ids,clq,eids),f'margin={gap} rows={len(rows)}'
                return x,(ids,clq,eids),'dual rounding did not certify'
            violation=x[self.i]+x[self.j]-x[self.k]-1
            add=np.flatnonzero((violation>1e-7)&(~union_cut))
            if len(add)>5500:
                add=add[np.argpartition(violation[add],-5500)[-5500:]]
            union_cut[add]=True
            prev=len(cliques)
            if self.mode in ('clique','dense','guarded','credit','conditioned','overlap'):
                self.separate_cliques(x,cliques)
            extra=(self.ekr_matrix[:,:-1]@x-self.ekr_rhs)>1.e-7
            extra &= admissible
            new=extra & ~dense
            dense |= extra
            if len(add)==0 and len(cliques)==prev and not np.any(new):
                break
        return last,(np.flatnonzero(union_cut),sorted(cliques),np.flatnonzero(dense)),f'relaxation={lp.fun:.6g}'

    def pick(self,fixed,values):
        on=self.known|{a for a in fixed if fixed[a]}
        off={a for a in fixed if not fixed[a]}
        domain=on|off
        pool={a for a in self.B if a not in domain and not any((a|b) in off for b in on)}
        live=[g for g in range(len(self.perm)) if all(fixed.get(int(self.perm_masks[g,a]))==v
            for a,v in fixed.items())]
        for only_triples in (True,False):
            unseen=set(pool)
            best=None
            for a in sorted(pool):
                if a not in unseen or (only_triples and a.bit_count()!=3):continue
                seen={a:self.eye};todo=[a]
                while todo:
                    b=todo.pop()
                    for g in live:
                        c=int(self.perm_masks[g,b])
                        if c in seen:continue
                        prev=seen[b]
                        seen[c]=tuple(prev[t] for t in self.perm[g]);todo.append(c)
                unseen.difference_update(seen)
                if set(seen)&domain:continue
                w=[values[self.ids[b]] for b in seen]
                if max(w)<1e-7:continue
                priority=(sum(w)/(1.22**(a.bit_count()-3)),-a)
                if best is None or priority>best[0]:best=priority,a,sorted(seen.items())
            if best:return best[1:]
        return None


def run(args):
    shape=shapes(args.n,args.coatoms)[args.shape]
    board=Board(args.n,shape,args.mode)
    args.directory.mkdir(parents=True,exist_ok=True)
    nsolves=0
    print(f'{shape=} {board.V=} {len(board.i)=}',flush=True)
    def tree(fixed,prior,depth,tag):
        nonlocal nsolves
        p=args.directory/(tag+'.json')
        if p.is_file():
            obj=json.loads(p.read_text())
            if {int(a):v for a,v in obj['fixed'].items()}==fixed:
                print(tag,'reuse',flush=True)
                return obj
        nsolves+=1
        if nsolves>args.nodes:return None
        start=monotonic()
        result,aux,msg=board.solve(fixed,prior,args.lp,args.ipm,args.rounds)
        print(tag,nsolves,msg,round(monotonic()-start,1),flush=True)
        if isinstance(result,list):
            obj=dict(fixed=fixed,rows=result)
        else:
            if result is None or depth>=args.depth:return None
            got=board.pick(fixed,result)
            if got is None:return None
            a,w=got
            print(tag,'branch',a,len(w),flush=True)
            zero=tree(fixed|{b:False for b,_ in w},aux,depth+1,tag+'0')
            if zero is None:return None
            one=tree(fixed|{a:True},aux,depth+1,tag+'1')
            if one is None:return None
            obj=dict(fixed=fixed,branch=a,wires=w,zero=zero,one=one)
        q=p.with_suffix('.tmp')
        q.write_text(json.dumps(obj))
        q.replace(p)
        return obj
    yes=set(args.present);no=set(args.absent)
    if (yes&no) or (yes|no)-set(board.B) or no&board.known:
        raise ValueError('inadmissible initial fixed masks')
    fixed={x:True for x in sorted(yes)}|{x:False for x in sorted(no)}
    found=tree(fixed,([],[],[]),0,'root')
    if not found:
        print('OPEN')
        return 1
    complete=args.directory/'complete.json'
    tmp=complete.with_suffix('.tmp')
    tmp.write_text(json.dumps(dict(shape=shape,tree=found,mask=sum(1<<a for a in board.B))))
    tmp.replace(complete)
    print('CANDIDATE COMPLETE (Lean replay still required)')
    return 0


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int)
    p.add_argument('coatoms',type=int)
    p.add_argument('shape',type=int)
    p.add_argument('directory',type=Path)
    p.add_argument('--mode',choices=['pair','clique','dense','guarded','credit','conditioned','overlap'],default='pair')
    p.add_argument('--lp',type=int,default=100)
    p.add_argument('--ipm',type=int,default=130)
    p.add_argument('--nodes',type=int,default=2000)
    p.add_argument('--depth',type=int,default=48)
    p.add_argument('--present',nargs='*',type=int,default=[])
    p.add_argument('--absent',nargs='*',type=int,default=[])
    p.add_argument('--rounds',type=int,default=36)
    raise SystemExit(run(p.parse_args()))
