import DagFiveMemo

open DagPathSquare
open scoped BigOperators

namespace DagSix

set_option maxRecDepth 20000
set_option maxHeartbeats 0

abbrev Mask := Fin (2^15)
def graph (m : Mask) : Graph 6 := fun i j =>
  if i<j then (BitVec.ofFin m).getLsbD (j.val*(j.val-1)/2+i.val) else false

def pack (G : Graph 6) : Mask :=
  (BitVec.ofBoolListLE [
    G 0 1,
    G 0 2,G 1 2,
    G 0 3,G 1 3,G 2 3,
    G 0 4,G 1 4,G 2 4,G 3 4,
    G 0 5,G 1 5,G 2 5,G 3 5,G 4 5] : BitVec 15).toFin

theorem unpack (G : Graph 6) (gF : Forward G) : graph (pack G)=G := by
  funext i j
  by_cases e : i<j
  · unfold graph
    rw [if_pos e]
    simp only [pack,BitVec.ofFin_toFin,BitVec.getLsbD_ofBoolListLE]
    fin_cases i <;> fin_cases j
    all_goals first | (exfalso; revert e; decide) | rfl
  · have f : G i j=false := Bool.eq_false_iff.mpr (fun h=>e (gF _ _ h))
    simp [graph,e,f]

theorem graph_forward (m : Mask) : Forward (graph m) := by
  intro i j h
  by_contra e
  simp [graph,e] at h

def modulus : Nat := 4294967291
def score (k : Nat) : Nat :=
  let a := k+1234567
  let b := (a*a)%modulus
  (((b*b)%modulus)*a)%modulus

def key (G : Graph 6) : Nat :=
  (∑ p, score (DagFive.deckKey (card G p))) % modulus

private theorem sameDeck_of_iso {G H : Graph (n+1)} (h : Iso G H) : SameDeck G H := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ,fun p=>⟨inducedPerm σ p,fun i j=>?_⟩⟩
  unfold card
  rw [inducedPerm_apply,inducedPerm_apply]
  exact hσ _ _

theorem key_eq {G H : Graph 6} (d : SameDeck G H) : key G=key H := by
  obtain ⟨π,hπ⟩ := d
  unfold key
  apply congrArg (fun z : Nat=>z%modulus)
  calc
    _ = ∑ p,score (DagFive.deckKey (card H (π p))) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [DagFive.deckKey_eq (sameDeck_of_iso (hπ p))]
    _ = _ := Equiv.sum_comp π (fun p=>score (DagFive.deckKey (card H p)))

def mapCode (c : Nat) (i : Fin 6) : Fin 6 :=
  ⟨(c / 6^i.val)%6, Nat.mod_lt _ (by decide)⟩

def slot (block width offset : Nat) : Nat :=
  (block >>> (width*offset)) % 2^width

end DagSix
