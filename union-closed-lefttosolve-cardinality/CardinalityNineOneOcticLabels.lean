import CardinalityNineBlockLabels
import CardinalityNineOneOcticTables
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

private theorem disjoint_omissions (U A B : Finset V) (h : A ∪ B = U) :
    Disjoint (U \ A) (U \ B) := by
  apply Finset.disjoint_left.mpr
  intro z hzA hzB
  have hz : z ∈ A ∪ B := h.symm ▸ (mem_sdiff.mp hzA).1
  exact (mem_union.mp hz).elim (mem_sdiff.mp hzA).2 (mem_sdiff.mp hzB).2

/-- Mark the point omitted by the octic, a largest member containing it,
and optionally a second sextic containing it. The two sextic omissions
must be disjoint; their union would otherwise force a larger proper set. -/
theorem encode_nine_point_octic
    (U O D B : Finset V) (r : Fin 4) (x : V)
    (hU : U.card = 9) (hO : O ⊆ U) (hD : D ⊆ U) (hB : B ⊆ U)
    (ho : U \ O = {x}) (hxD : x ∈ D) (hxB : x ∈ B)
    (hd : D.card = (r.val+3))
    (hb : B = U ∨ r = 3 ∧ B.card = 6 ∧ D ∪ B = U) :
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ x < 512, ∃ A ⊆ U, enc A = x) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A, (enc A).testBit 8 = true ↔ x ∈ A) ∧ enc O = 255 ∧
      enc D = octicOutside (r.val+3) ∧ (B = U ∨ enc B = 483) := by
  classical
  let P (i : Fin 3) : Finset V := if i.val = 0 then U \ O else if i.val = 1 then U \ D else U \ B
  let Q (i : Fin 3) : Finset (Fin 9) := if i.val = 0 then bitset 256
    else if i.val = 1 then bitset (511 ^^^ octicOutside (r.val+3))
    else if B = U then ∅ else bitset 28
  have B0 : (P 0) = {x} := ho
  have Psub (i : Fin 3) : P i ⊆ U := by fin_cases i <;> exact sdiff_subset
  have rco : ∀ s : Fin 4, (bitset (511 ^^^ octicOutside (s.val+3))).card = 9-(s.val+3) :=
    by decide +kernel
  have c0 : (bitset 256).card = 1 := by decide +kernel
  have c28 : (bitset 28).card = 3 := by decide +kernel
  have same (i : Fin 3) : (P i).card = (Q i).card := by
    fin_cases i
    · change (U \ O).card = (bitset 256).card
      rw [ho,card_singleton,c0]
    · change (U \ D).card = (bitset (511 ^^^ octicOutside (r.val+3))).card
      rw [card_sdiff_of_subset hD,hU,hd,rco]
    · change (U \ B).card = (if B = U then (∅ : Finset (Fin 9)) else bitset 28).card
      by_cases e : B = U
      · simp [e]
      have b6 := (hb.resolve_left e).2.1
      rw [if_neg e,card_sdiff_of_subset hB,hU,b6,c28]
  have fD : Disjoint (U \ O) (U \ D) := by
    rw [ho]
    exact Finset.disjoint_left.mpr (fun z hz h => (mem_sdiff.mp h).2 (mem_singleton.mp hz ▸ hxD))
  have fB : Disjoint (U \ O) (U \ B) := by
    rw [ho]
    exact Finset.disjoint_left.mpr (fun z hz h => (mem_sdiff.mp h).2 (mem_singleton.mp hz ▸ hxB))
  have dB : Disjoint (U \ D) (U \ B) := by
    rcases hb with e|e
    · simp [e]
    · exact disjoint_omissions _ _ _ e.2.2
  have disP (i j : Fin 3) (h : i ≠ j) : Disjoint (P i) (P j) := by
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (h rfl) | exact fD | exact fB | exact dB |
      exact fD.symm | exact fB.symm | exact dB.symm
  have a01 : ∀ s : Fin 4, Disjoint (bitset 256) (bitset (511 ^^^ octicOutside (s.val+3))) :=
    by decide +kernel
  have a02 : Disjoint (bitset 256) (bitset 28) := by decide +kernel
  have a12 : Disjoint (bitset (511 ^^^ octicOutside (3+3))) (bitset 28) := by decide +kernel
  let Qb : Finset (Fin 9) := if B = U then ∅ else bitset 28
  have qb0 : Disjoint (bitset 256) Qb := by
    by_cases e : B = U
    · simp [Qb,e]
    · simpa [Qb,e] using a02
  have qb1 : Disjoint (bitset (511 ^^^ octicOutside (r.val+3))) Qb := by
    by_cases e : B = U
    · simp [Qb,e]
    · have z : r = 3 := (hb.resolve_left e).1
      subst r
      simpa [Qb,e] using a12
  have disQ (i j : Fin 3) (h : i ≠ j) : Disjoint (Q i) (Q j) := by
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (h rfl) | exact a01 r | exact qb0 | exact qb1 |
      exact (a01 r).symm | exact qb0.symm | exact qb1.symm
  obtain ⟨enc,lim,rank,surj,join,inj,inter,mark,cm⟩ :=
    encode_nine_mark_blocks U hU P Q Psub same disP disQ
  have xU : x ∈ U := (mem_sdiff.mp (ho.symm ▸ mem_singleton_self _)).1
  have ex : enc ({x} : Finset V) = 256 := by
    have h := mark (0 : Fin 3)
    change enc (U \ O) = bits (bitset 256) at h
    rw [ho] at h
    exact h.trans (by decide +kernel)
  have rest (A : Finset V) : (enc A).testBit 8 = true ↔ x ∈ A := by
    have h := inter A {x}
    rw [ex] at h
    have andTest := congrArg (fun n : ℕ => n.testBit 8) h
    rw [Nat.testBit_and,show Nat.testBit 256 8 = true by decide,Bool.and_true] at andTest
    by_cases ht : x ∈ A
    · have eq : A ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr ht)
      rw [eq,ex,show Nat.testBit 256 8 = true by decide] at andTest
      simp [ht,andTest.symm]
    · have eq : A ∩ {x} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact ht ((mem_singleton.mp (mem_inter.mp hz).2) ▸ (mem_inter.mp hz).1)
      have z : enc (∅ : Finset V) = 0 := widthZero _ (lim _) (rank _ (empty_subset _))
      rw [eq,z] at andTest
      simp [ht,andTest.symm]
  have oct : enc O = 255 := by
    have h := cm (0 : Fin 3)
    change enc (U \ (U \ O)) = bits ((univ : Finset (Fin 9)) \ bitset 256) at h
    rw [Finset.sdiff_sdiff_eq_self hO] at h
    exact h.trans (by decide +kernel)
  have out : enc D = octicOutside (r.val+3) := by
    have h := cm (1 : Fin 3)
    change enc (U \ (U \ D)) = bits ((univ : Finset (Fin 9)) \ bitset (511 ^^^ octicOutside (r.val+3))) at h
    rw [Finset.sdiff_sdiff_eq_self hD] at h
    have w : ∀ i : Fin 4,
        bits ((univ : Finset (Fin 9)) \ bitset (511 ^^^ octicOutside (i.val+3))) =
          octicOutside (i.val+3) := by decide +kernel
    exact h.trans (w r)
  refine ⟨enc,lim,rank,surj,join,inj,rest,oct,out,?_⟩
  by_cases e : B = U
  · exact Or.inl e
  · right
    have h := cm (2 : Fin 3)
    change enc (U \ (U \ B)) = bits ((univ : Finset (Fin 9)) \ Qb) at h
    rw [Finset.sdiff_sdiff_eq_self hB] at h
    have aux : Qb = bitset 28 := if_neg e
    rw [aux] at h
    exact h.trans (by decide +kernel)

#print axioms encode_nine_point_octic
end UnionClosedBoundary
