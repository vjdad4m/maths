"""Emit Lean modules for exact certificate replay on eleven or twelve points."""
import argparse
import json
from pathlib import Path
import re

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('candidate',type=Path)
p.add_argument('prefix')
p.add_argument('--points',type=int,choices=[11,12],default=11)
p.add_argument('--mode',choices=['pair','clique','dense','guarded','credit','conditioned','overlap'],default='pair')
a=p.parse_args()
if not re.fullmatch('[A-Z][A-Za-z0-9]*',a.prefix):
    p.error('prefix must be a Lean identifier starting with an uppercase letter')
n=a.points
if n==12 and a.mode!="pair":
    p.error("at twelve points only the basic pairwise checker is currently supported")
q=a.prefix
v=q[0].lower()+q[1:]
dense=a.mode in ('dense','guarded','credit','conditioned','overlap')
strong=a.mode=='clique' or dense
obj=json.loads(a.candidate.read_text())
if sum(c+l for c,l in obj['shape'])!=n:
    p.error('the chosen width does not match the candidate shape')
parts=[]
def visit(node,parent=None,one=None):
    i=len(parts); parts.append((node,parent,one))
    if 'branch' in node:
        node['z']=visit(node['zero'],i,False)
        node['o']=visit(node['one'],i,True)
    return i
visit(obj['tree'])
T='DenseShapeUnsat' if dense else 'StrongShapeUnsat' if strong else 'ShapeUnsat'
L='DenseLPCombo' if dense else 'StrongLPCombo' if strong else 'ShapeLPCombo'
shape=v+'Shape'
slots=v+'Slots'
fix=lambda i:v+f'Fix{i}'
wire=lambda i:v+f'Wires{i}'
node=lambda i:v+f'Node{i}'
check=lambda i:v+f'OrbitOK{i}'
rows=lambda i:v+f'Rows{i}'
groups=lambda a,n:[a[i:i+n] for i in range(0,len(a),n)]
fmt=lambda z:(('true' if z else 'false') if isinstance(z,bool) else str(z))
def write(name,im,body):
    s=''.join(f'import {i}\n' for i in dict.fromkeys(im))
    s+='\nnamespace UnionClosedBoundary.FiniteMask\nopen Finset NineMask\n'
    s+='set_option maxRecDepth 55000\nset_option maxHeartbeats 40000000\nset_option synthInstance.maxHeartbeats 3500000\n\n'
    s+=body+'\nend UnionClosedBoundary.FiniteMask\n'
    f=Path(name+'.lean')
    if not f.exists() or f.read_text()!=s:f.write_text(s)
d=f'def {shape} : OmissionShape := {repr(obj["shape"]).replace("[[","[(").replace("], [","), (").replace("]]",")]")}\n'
d+=f'def {slots} : ℕ := {obj["mask"]}\n'
if n==11:
    d+=f'theorem {slots}_ok : binaryLPSlots {n} {shape} {slots} := by decide +kernel\n'
for i,(t,parent,one) in enumerate(parts):
    if parent is None:
        data='['+', '.join(f'({k},{fmt(bool(w))})' for k,w in t['fixed'].items())+']'
    else:
        prev=parts[parent][0]
        data=f'({prev["branch"]},true) :: {fix(parent)}' if one else f'({wire(parent)}.map (fun p => (p.1,false))) ++ {fix(parent)}'
    d+=f'def {fix(i)} : List (ℕ×Bool) := {data}\n'
    if 'wires' in t:
        chunks=groups(t['wires'],7)
        t['chunks']=len(chunks)
        for j,g in enumerate(chunks):
            seq=',\n  '.join(f'({b},{permutation})' for b,permutation in g)
            d+=f'def {wire(i)}_{j} : List (ℕ×MaskRewire {n}) := [\n  {seq}]\n'
        names=' ++ '.join(f'{wire(i)}_{j}' for j in range(t['chunks']))
        d+=f'def {wire(i)} : List (ℕ×MaskRewire {n}) := {names}\n'
write(q+'Data',['CardinalityOrbitSortedCheck',
 'CardinalityFiniteDenseProofTree' if dense else 'CardinalityFiniteStrongProofTree' if strong else 'CardinalityFiniteOmissionProofTree',
 'CardinalityElevenDenseFast' if dense else 'CardinalityElevenStrongFast' if strong else ('CardinalityElevenLPFast' if n==11 else 'CardinalityTwelveLPFast')],d)
if n==12:
    block_names=[q+f'SlotTile{c}' for c in range(16)]
    for c,name in enumerate(block_names):
        thm=f"""theorem {slots}_tile{c} : ∀ a : Fin 256,
    {slots}.testBit ({c}*256+a.val)=shapeLPSlot 12 {shape} ({c}*256+a.val) := by
  decide +kernel"""
        write(name,[q+'Data'],thm)
    h=f"""theorem {slots}_ok : binaryLPSlots 12 {shape} {slots} := by
  apply binary_twelve_slots_of_tiles
  intro c a
  have hc := c.isLt
  rcases (show {' ∨ '.join(f'c.val={c}' for c in range(16))} by omega) with {'|'.join(['e']*16)}
"""
    h+=''.join(f'  · rw [e]; exact {slots}_tile{c} a\n' for c in range(16))
    write(q+'SlotProof',block_names,h)
im=[q+'Data']
for i,(t,_,_) in enumerate(parts):
    if 'rows' in t:
        def render(row):
            c,k,*r=row
            body=f'.{k} '+' '.join(fmt(z) for z in r)
            if k not in ('ekr','guard','credit','triple','overlap5','overlapBonus'):
                if strong and k!='clique':body=f'.base ({body})'
                if dense:body=f'.core ({body})'
            return f'({c}, {body})'
        seq=',\n  '.join(', '.join(g) for g in groups(list(map(render,t['rows'])),5))
        theorem='densePass_from_elevenDense' if dense else 'strongPass_from_elevenStrong' if strong else ('lpPass_from_elevenFast' if n==11 else 'lpPass_from_twelveFast')
        passes='(by decide +kernel) '* (3 if strong else 2)
        body=f'''def {rows(i)} : {L} {n} := [
  {seq}]

def {node(i)} : {T} {n} {shape} {fix(i)} :=
  .leaf {rows(i)} ({theorem} {shape} (shapeKnown {n} {shape}) {fix(i)}
    {rows(i)} {slots} {slots}_ok {passes.strip()})

#print axioms {node(i)}'''
        name=q+f'Leaf{i}'
        write(name,[q+'Data' if n==11 else q+'SlotProof'],body); im.append(name)
    else:
        group_names=[]
        for j in range(t['chunks']):
            name=q+f'Orbit{i}Part{j}'
            g=f'{wire(i)}_{j}'
            thm=f'{check(i)}Part{j}'
            body=f'''private theorem fast : ∀ b∈{g}, orbitChoiceSorted {shape} {fix(i)} {t["branch"]} b := by
  decide +kernel

theorem {thm} : ∀ b∈{g}, orbitChoiceValid {shape} {fix(i)} {t["branch"]} b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)'''
            write(name,[q+'Data'],body); group_names.append(name)
        body=f'theorem {check(i)} : ∀ b∈{wire(i)}, orbitChoiceValid {shape} {fix(i)} {t["branch"]} b := by\n'
        if t['chunks']==1:
            body+=f'  exact {check(i)}Part0\n'
        else:
            partsName=' ++ '.join(f'{wire(i)}_{j}' for j in range(t['chunks']))
            body+=f'  intro b h\n  change b ∈ ({partsName}) at h\n'
            for j in range(t['chunks']-1,0,-1):
                body+='  apply (List.mem_append.mp h).elim\n  rotate_left\n'
                body+=f'  · exact {check(i)}Part{j} b\n  intro h\n'
            body+=f'  exact {check(i)}Part0 b h\n'
        name=q+f'Orbit{i}'
        write(name,group_names,body); im.append(name)
b=''
for i in reversed(range(len(parts))):
    t=parts[i][0]
    if 'branch' not in t:continue
    qualifier='private ' if i else ''
    b+=f'{qualifier}def {node(i)} : {T} {n} {shape} {fix(i)} :=\n'
    b+=f'  .orbit {t["branch"]} {wire(i)} {check(i)} {node(t["z"])} {node(t["o"])}\n\n'
if not obj['tree']['fixed']:
    sound='cardinalityWeighted_dense_shape_proof' if dense else 'cardinalityWeighted_strong_shape_proof' if strong else 'cardinalityWeighted_shape_proof'
    b+=f'''theorem {v}Sound
    {{V : Type*}} [DecidableEq V] {{F : Finset (Finset V)}} {{U : Finset V}}
    (E : OmissionShapeEncoding {n} F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape={shape}) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card :=
  {sound} F U E hsub hu hmin (sh.symm ▸ {node(0)})

#print axioms {v}Sound
'''
b+=f'\n#print axioms {node(0)}\n'
write(q,im,b)
print(f'{q}: {len(parts)} nodes, {len(im)} immediate imports')
