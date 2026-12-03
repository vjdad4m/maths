import DagSixBase

open DagPathSquare
open scoped BigOperators

namespace DagSeven

set_option maxRecDepth 20000
set_option maxHeartbeats 0

abbrev Mask := Fin (2^21)
def graph (m : Mask) : Graph 7 := fun i j =>
  if i<j then (BitVec.ofFin m).getLsbD (j.val*(j.val-1)/2+i.val) else false

def pack (G : Graph 7) : Mask :=
  (BitVec.ofBoolListLE [
    G 0 1,
    G 0 2,G 1 2,
    G 0 3,G 1 3,G 2 3,
    G 0 4,G 1 4,G 2 4,G 3 4,
    G 0 5,G 1 5,G 2 5,G 3 5,G 4 5,
    G 0 6,G 1 6,G 2 6,G 3 6,G 4 6,G 5 6] : BitVec 21).toFin

theorem unpack (G : Graph 7) (gF : Forward G) : graph (pack G)=G := by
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

def modulus : Nat := 2^64

def score (k : Nat) : Nat :=
  let a := (k+0x9e3779b97f4a7c15)%modulus
  let b := ((a ^^^ (a >>> 30))*0xbf58476d1ce4e5b9)%modulus
  let c := ((b ^^^ (b >>> 27))*0x94d049bb133111eb)%modulus
  c ^^^ (c >>> 31)

def key (G : Graph 7) : Nat :=
  (∑ p, score (DagSix.key (card G p))) % modulus

theorem sameDeck_of_iso {G H : Graph (n+1)} (h : Iso G H) : SameDeck G H := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ,fun p=>⟨inducedPerm σ p,fun i j=>?_⟩⟩
  unfold card
  rw [inducedPerm_apply,inducedPerm_apply]
  exact hσ _ _

theorem key_eq {G H : Graph 7} (d : SameDeck G H) : key G=key H := by
  obtain ⟨π,hπ⟩ := d
  unfold key
  apply congrArg (fun z : Nat=>z%modulus)
  calc
    _ = ∑ p,score (DagSix.key (card H (π p))) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [DagSix.key_eq (sameDeck_of_iso (hπ p))]
    _ = _ := Equiv.sum_comp π (fun p=>score (DagSix.key (card H p)))

def mapCode (c : Nat) (i : Fin 7) : Fin 7 :=
  ⟨(c / 7^i.val)%7,Nat.mod_lt _ (by decide)⟩

#print axioms key_eq
end DagSeven
