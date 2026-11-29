from pathlib import Path
import ast
from itertools import batched
p=Path(__file__).resolve().parent
raw=(p/'local/CardinalitySevenData.lean').read_text()
data=ast.literal_eval(raw.split('actions := (#')[1].split(' : Array')[0])
files=[]
init='''import CardinalitySevenSymmetry

namespace UnionClosedBoundary.Search.Seven

open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev PermRow := List Nat × List Nat

def inverseLookup (q : List Nat) (k : Fin 7) : Fin 7 :=
  Fin.ofNat 7 (q[k.val]?.getD 0)

def actionCheck (r : PermRow) : Bool :=
  decide (∀ i j : Fin 7, inverseLookup r.2 i = inverseLookup r.2 j → i = j) &&
  decide (∀ i : Fin 7, i.val < 3 ↔ (inverseLookup r.2 i).val < 3) &&
  (Array.finRange 128).all (fun m => act r.1 m == pullMask (inverseLookup r.2) m)

theorem original_act_of_check (r : PermRow) (hr : actionCheck r = true) :
    ∃ e : Equiv.Perm (Fin 7), anchor.map e.toEmbedding = anchor ∧
        ∀ m, (original (act r.1 m)).map e.toEmbedding = original m := by
  simp only [actionCheck, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨hi,hfix⟩,heval⟩ := hr
  let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (inverseLookup r.2)
    ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨e, ?_, ?_⟩
  · ext k
    obtain ⟨j,rfl⟩ := e.surjective k
    have range (k : Fin 7) : k ∈ anchor ↔ k.val < 3 := by
      revert k
      decide +kernel
    change e j ∈ anchor.map e.toEmbedding ↔ e j ∈ anchor
    simp only [Finset.mem_map_equiv]
    rw [e.symm_apply_apply, range, range]
    exact hfix j
  · intro m
    have hm : m ∈ Array.finRange 128 := by
      exact Array.mem_of_getElem? (show (Array.finRange 128)[m.val]? = some m by
        
        simp)
    have h := beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp heval m hm)
    rw [h]
    exact original_pullMask e m

'''
chunks=list(batched(data,3))
print(init)
for i,rs in enumerate(chunks):
    pairs=[f'({r},{[r.index(j) for j in range(7)]})' for r in rs]
    print(f'def prChunk{i} : Array PermRow := #[' + ','.join(pairs)+']')
    print(f'private theorem prChunk{i}_ok : prChunk{i}.all actionCheck = true := by decide +kernel')
cs=','.join(f'prChunk{i}' for i in range(len(chunks)))
print(f'''
def permRows : Array PermRow :=
  (#[{cs}]).foldl (· ++ ·) #[]

private theorem append_actions (L : List (Array PermRow)) (A : Array PermRow)
    (hA : A.all actionCheck = true)
    (hL : ∀ B ∈ L, B.all actionCheck = true) :
    (L.foldl (· ++ ·) A).all actionCheck = true := by
  induction L generalizing A with
  | nil => exact hA
  | cons B L ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [Array.all_append, hA, hL B (List.Mem.head _)]
      rfl
    · intro X hx
      exact hL X (List.Mem.tail _ hx)

theorem permRows_all : permRows.all actionCheck = true := by
  unfold permRows
  rw [← Array.foldl_toList]
  apply append_actions
  · decide +kernel
  · intro B hB
    change B ∈ [{cs}] at hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with '''+' | '.join(['rfl']*len(chunks)))
for i in range(len(chunks)):
    print(f'    · exact prChunk{i}_ok')
print('''
theorem permRows_project :
    permRows.map Prod.fst = (#['''+','.join(map(str,data))+'''] : Array (List Nat)) := by
  decide +kernel

theorem action_semantics (i : Nat) (π : Mask → Mask) (hi : sys.actions[i]? = some π) :
    ∃ e : Equiv.Perm (Fin 7), anchor.map e.toEmbedding = anchor ∧
        ∀ m, (original (π m)).map e.toEmbedding = original m := by
  unfold sys at hi
  change ((_ : Array (List Nat)).map act)[i]? = some π at hi
  rw [← permRows_project, Array.map_map, Array.getElem?_map] at hi
  cases h : permRows[i]? with
  | none => simp [h] at hi
  | some r =>
    rw [h, Option.map_some] at hi
    injection hi with he
    subst π
    exact original_act_of_check r
      (Array.all_eq_true_iff_forall_mem.mp permRows_all r (Array.mem_of_getElem? h))

theorem bad_has_model (h : ∃ F, Bad F) : ∃ b, Agrees initialMask b ∧ Valid sys b :=
  exists_model_of_bad action_semantics h

#print axioms bad_has_model

end UnionClosedBoundary.Search.Seven
''')
