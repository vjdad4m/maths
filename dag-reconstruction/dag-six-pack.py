# Generates the checked-in Lean data tables, not any proofs.
from pathlib import Path
import sys
from collections import defaultdict

if len(sys.argv)!=3:
    raise SystemExit('usage: python3 dag-six-pack.py DATA_FILE OUTPUT_MODULE_DIR')
p=Path(sys.argv[2])
p.mkdir(parents=True,exist_ok=True)
seed, score_s, witness_s, *rep_s = Path(sys.argv[1]).read_text().splitlines()
assert int(seed)==1234567
scores=list(map(int,score_s.split()))
witnesses=list(map(int,witness_s.split()))
codex={v:i for i,v in enumerate(sorted(set(witnesses)))}

def packed(a,step):
    assert all(x<1<<step for x in a)
    return hex(sum(v<<(step*i) for i,v in enumerate(a)))

def write(name,body,imp="DagSixBase"):
    (p/f'{name}.lean').write_text(f'import {imp}\n\nnamespace DagSix\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'+body+'\nend DagSix\n')

def table(name,values,width):
    return 'def '+name+' : Nat → Nat\n'+''.join('  | '+str(i)+' => '+packed(row,width)+'\n' for i,row in enumerate(values))+'  | _ => 0\n'

def chunks(seq,n):return [seq[j:j+n] for j in range(0,len(seq),n)]

write('DagSixScores',table('scoreWord',chunks(scores,32),32)+'''
def cachedScore (m : Fin (2^10)) : Nat := slot (scoreWord (m.val/32)) 32 (m.val%32)

def chunkFive (b i : Fin 32) : Fin (2^10) :=
  ⟨32*b.val+i.val, by have := b.isLt; have := i.isLt; omega⟩
''')

buckets=defaultdict(list)
for s in rep_s:
    k,m=map(int,s.split())
    buckets[k%256].append(((k//256+1)<<15)|m)
assert max(map(len,buckets.values()))<=40
write('DagSixDecode',table('decodeBucket',[buckets[i] for i in range(256)],40)+'''
def select (packed tag : Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 =>
    let w := packed % 2^40
    if w = 0 then 0
    else if w / 2^15 = tag then w % 2^15
    else select (packed >>> 40) tag fuel

def decode (key : Nat) : Mask :=
  Fin.ofNat (2^15) (select (decodeBucket (key%256)) (key/256+1) 40)
''')

write('DagSixWitnesses',table('witnessWord',chunks([codex[x] for x in witnesses],256),9)+
      '\n'+table('permutationWord',chunks(list(codex),16),32)+'''
def witness (m : Mask) : Nat :=
  let j := slot (witnessWord (m.val/256)) 9 (m.val%256)
  slot (permutationWord (j/16)) 32 (j%16)

def forwardWitness (m : Mask) : Fin 6 → Fin 6 := mapCode (witness m % 2^16)
def reverseWitness (m : Mask) : Fin 6 → Fin 6 := mapCode (witness m >>> 16)
''')

def transform(name,decl,group_len,n):
    f=p/f'{name}.lean'
    a=f.read_text()
    start=a.index('def '+decl+' ')
    stop=a.index('  | _ => 0',start)+len('  | _ => 0')
    lines=a[start:stop].splitlines()[1:-1]
    assert len(lines)==n,(decl,len(lines),n)
    groups=[]
    for b in range(0,n,group_len):
        i=b//group_len
        nm=f'{name}Data{i:02d}'
        group=f'{decl}{i:02d}'
        g='import DagSixBase\n\nnamespace DagSix\n\ndef '+group+' : Nat → Nat\n'
        for j,l in enumerate(lines[b:b+group_len]):
            g+=f'  | {j} => '+l.split(' => ')[1]+'\n'
        g+='  | _ => 0\n\nend DagSix\n'
        (p/f'{nm}.lean').write_text(g)
        groups.append((nm,group))
    body=f'def {decl} (k : Nat) : Nat :=\n  let i := k%{group_len}\n  match k/{group_len} with\n'
    for b,(_,group) in enumerate(groups):body+=f'  | {b} => {group} i\n'
    body+='  | _ => 0'
    f.write_text(''.join(f'import {nm}\n' for nm,_ in groups)+(a[:start]+body+a[stop:]).replace("import DagSixBase\n","",1))
transform('DagSixDecode','decodeBucket',32,256)
transform('DagSixWitnesses','witnessWord',16,128)
