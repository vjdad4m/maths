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
console.log(JSON.stringify({masks,lex,initial,trace}));
