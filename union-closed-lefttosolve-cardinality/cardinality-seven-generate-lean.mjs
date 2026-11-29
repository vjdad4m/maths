const n = 7;
const full = 127;
const pop = x => x === 0 ? 0 : (x & 1) + pop(x >> 1);
const masks = Array.from({length:128}, (_,i)=>i).filter(x=>pop(x)<=4 || x===full);
const index = new Map(masks.map((x,j)=>[x,j]));
const len = masks.length;
const score = Array.from({length:n}, (_,k)=>masks.map(x=>
  (x & (1<<k)) ? -(n-pop(x)+1) : n-pop(x)));
const rows = [];
for(let a=1; a<=full; a++){
  const vertices=Array.from({length:n}, (_,k)=>k).filter(k=>(a>>k)&1);
  if(vertices.length<=2 || vertices.length>=5)
    rows.push([masks.map((_,j)=>vertices.reduce((s,k)=>s+score[k][j],0)), -vertices.length]);
}
const horns=[];
for(let x=0; x<len; x++) for(let y=x+1; y<len; y++){
  const meet=masks[x]&masks[y];
  if(meet!==0 && meet!==masks[x] && meet!==masks[y]) horns.push([x,y,index.get(meet)]);
}
const perm=a=>a.length ? a.flatMap(v=>perm(a.filter(x=>x!==v)).map(q=>[v,...q])) : [[]];
const action=[];
for(const p of perm([0,1,2])) for(const q of perm([3,4,5,6])){
  const f=[...p,...q];
  if(!f.every((k,i)=>k===i))
    action.push(masks.map(v=>index.get(f.reduce((s,k,j)=>s|(((v>>j)&1)<<k),0))));
}
const lex=Array.from({length:len}, (_,i)=>i).sort((a,b)=>pop(masks[b])-pop(masks[a])||masks[a]-masks[b]);

/* Each command gives a reason and its indexed constraint.
 * 0 = lex conflict, 1 = lex forced, 2 = Horn conflict, 3 = Horn forced,
 * 4 = row conflict, 5 = row forced, 6 = branch (false first, true second).
 * Trace is preorder; fixed variables before a branch persist into both children.
 */
const trace=[];
let nodes=0;
function search(state){
  nodes++;
  let changed=true;
  while(changed){
    changed=false;
    for(let p=0;p<action.length;p++) for(let l=0;l<lex.length;l++){
      const a=lex[l], b=action[p][a];
      if(a===b) continue;
      const x=state[a], y=state[b];
      if(x===y && x!==-1) continue;
      if(x===0 && y===1) break;
      if(x===1 && y===0){trace.push([0,p,l]); return false;}
      if(x===1){trace.push([1,p,l,b,1]); state[b]=1; changed=true; continue;}
      if(y===0){trace.push([1,p,l,a,0]); state[a]=0; changed=true; continue;}
      break;
    }
    for(let h=0;h<horns.length;h++){
      const [a,b,c]=horns[h];
      if(state[a]===0 || state[b]===0 || state[c]===1) continue;
      if(state[a]===1 && state[b]===1){
        if(state[c]===0){trace.push([2,h]); return false;}
        trace.push([3,h,c,1]); state[c]=1; changed=true;
      }else if(state[c]===0 && state[a]===1){
        trace.push([3,h,b,0]); state[b]=0; changed=true;
      }else if(state[c]===0 && state[b]===1){
        trace.push([3,h,a,0]); state[a]=0; changed=true;
      }
    }
    for(let r=0;r<rows.length;r++){
      const [row,bound]=rows[r];
      let lower=0;
      for(let j=0;j<len;j++)
        if(state[j]===1 || (state[j]===-1 && row[j]<0)) lower+=row[j];
      if(lower>bound){trace.push([4,r]); return false;}
      for(let j=0;j<len;j++) if(state[j]===-1 && lower+Math.abs(row[j])>bound){
        const v=row[j]<0?1:0;
        trace.push([5,r,j,v]); state[j]=v; changed=true;
      }
    }
  }
  const split=lex.find(j=>state[j]===-1);
  if(split===undefined) return masks.filter((_,j)=>state[j]===1);
  trace.push([6,split]);
  for(const value of [0,1]){
    const branch=state.slice();
    branch[split]=value;
    const answer=search(branch);
    if(answer) return answer;
  }
  return false;
}
const initial=Array.from(masks,x=>[0,full,full^7].includes(x)?1:-1)
const result=search(Int8Array.from(initial));
if(result) throw new Error("unexpected satisfying assignment: "+result);
console.error({nodes,commands:trace.length});


let pc=0;
const clash=(p,op,i)=>{
  if(op<2){
    for(const a of lex) {
      const b=action[i][a];
      if(a===b)continue;
      if(p[a]<0 || p[b]<0)return false;
      if(p[a]!==p[b])return p[a]>p[b];
    }
    return false;
  }
  if(op<4){
    const [a,b,c]=horns[i];
    return p[a]===1 && p[b]===1 && p[c]===0;
  }
  const [c,lim]=rows[i];
  return c.reduce((s,w,j)=>s+(p[j]===1 ? w : p[j]===0 ? 0 : Math.min(0,w)),0)>lim;
};
function verify(p){
  for(;;){
    const [op,a,b,c,d]=trace[pc++];
    if(op===6){
      const q=p.slice();
      q[a]=0;
      verify(q);
      p[a]=1;
      return verify(p);
    }
    if(op%2===0){
      if(!clash(p,op,a))throw new Error("bad closing at "+pc);
      return;
    }
    const j=op===1?c:b,v=op===1?d:c;
    p[j]=1-v;
    if(!clash(p,op,a))throw new Error("bad unit at "+pc);
    p[j]=v;
  }
}
verify(Int8Array.from(initial));
if(pc!==trace.length)throw new Error("trailing certificate");
console.error("Independent replay checked all",pc,"commands.");
const finlist = xs => '['+xs.join(',')+']';
const hh=horns.map(([a,b,c])=>'('+[a,b,c].map(i=>masks[i]).join(',')+')');
const groups=[];
for(let i=0;i<hh.length;i+=75)groups.push('#['+hh.slice(i,i+75).join(',')+']');
const hornDefs=groups.map((h,i)=>'def hornChunk'+i+' : Array (Mask × Mask × Mask) := '+h).join('\n');
const hornStr='(#['+groups.map((_,i)=>'hornChunk'+i).join(',')+']).foldl (· ++ ·) #[]';
const pgroup=[];
for(const p of perm([0,1,2])) for(const q of perm([3,4,5,6])){
  const f=[...p,...q];
  if(!f.every((k,i)=>k===i))pgroup.push(f);
}
const rowSets=[];
for(let a=1; a<=full; a++)if(pop(a)<=2 || pop(a)>=5)rowSets.push(a);
const outs=[];
let name=0, idx=0, depth=0;
function build(){
  const [op,a,b,c,d]=trace[idx++];
  let out;
  if(op===6){
    const l=build(), r=build();
    out='.split '+masks[a]+' '+l+' '+r;
  }
  else {
    const kind=op<2?'lex':(op<4?'horn':'row');
    if(op%2===0) out='.close (.'+kind+' '+a+')';
    else {
      const i=op===1?c:b,v=op===1?d:c;
      out='.force '+masks[i]+' '+(v?'true':'false')+' (.'+kind+' '+a+') '+build();
    }
  }
  if(out.length>1600){
    const key='trace'+(name++);
    outs.push('def '+key+' : Trace (Fin 128) := '+out);
    return key;
  }
  return '('+out+')';
}
const root=build();
console.log(`import CardinalitySevenMasks

namespace UnionClosedBoundary.Search.Seven

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def size (x : Mask) : Nat := (List.range 7).countP (fun i => x.val.testBit i)

def eligible (x : Mask) : Bool := size x ≤ 4 || x.val == 127

def initialMask (x : Mask) : Option Bool :=
  if x.val == 0 || x.val == 127 || x.val == 120 then some true
  else if eligible x then none else some false

def signed (k : Nat) (x : Mask) : Int :=
  if x.val.testBit k then -((8 : Int) - size x) else (7 : Int) - size x

def weight (g : Nat) (x : Mask) : Int :=
  ((List.range 7).filter (fun k => g.testBit k)).foldl (fun t k => t + signed k x) 0

def act (p : List Nat) (x : Mask) : Mask :=
  ⟨((p.zipIdx).foldl (fun t (k,j) => if x.val.testBit j then t + 2^k else t) 0) % 128,
    Nat.mod_lt _ (by decide)⟩

def rows : Array ((Mask → Int) × Int) :=
  (#[${rowSets.join(',')}] : Array Nat).map (fun g => (weight g,-(size (Fin.ofNat 128 g) : Int)))

${hornDefs}

def sys : System Mask where
  horns := ${hornStr}
  rows := rows
  actions := (#[${pgroup.map(finlist).join(',')}] : Array (List Nat)).map act
  order := ${finlist(lex.map(i=>masks[i]))}

${outs.join('\n\n')}

def certificate : Trace Mask := ${root}

end UnionClosedBoundary.Search.Seven
`);
