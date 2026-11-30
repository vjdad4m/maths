import CardinalityBlockFiber
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- For two nonempty blocks, even the lowest possible fiber score is
nonnegative: the full two-block pattern pays for all three omissions. -/
theorem blockFiber_two_bound (sizes : Fin 2 → ℕ) (positive : ∀ i, 0<sizes i)
    (r : ℕ) (H : Finset (Finset (Fin 2))) (full : (univ : Finset (Fin 2))∈H) :
    0≤∑ Q∈H,blockFiberWeight sizes r Q := by
  classical
  let all : Finset (Finset (Fin 2)) := {∅,{0},{1},univ}
  have eq : (univ : Finset (Fin 2)).powerset=all := by decide +kernel
  have contained : H⊆all := by
    intro Q _
    exact eq ▸ mem_powerset.mpr (subset_univ Q)
  have cut : ∑ Q∈all\H,blockFiberWeight sizes r Q≤0 := by
    apply sum_nonpos
    intro Q q
    obtain ⟨ha,hn⟩ := mem_sdiff.mp q
    have ne : Q≠univ := fun e => hn (e.symm ▸ full)
    change Q∈({∅,{0},{1},univ} : Finset (Finset (Fin 2))) at ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|h
    · simp [blockFiberWeight]
      omega
    · simp [blockFiberWeight,Fin.sum_univ_two]
      omega
    · simp [blockFiberWeight,Fin.sum_univ_two]
      omega
    · exact (ne h).elim
  have fullSum : 0≤∑ Q∈all,blockFiberWeight sizes r Q := by
    have distinct0 : (∅ : Finset (Fin 2))∉({{0},{1},univ}:Finset (Finset (Fin 2))) := by decide +kernel
    have distinct1 : ({0} : Finset (Fin 2))∉({{1},univ}:Finset (Finset (Fin 2))) := by decide +kernel
    have distinct2 : ({1} : Finset (Fin 2))∉({univ}:Finset (Finset (Fin 2))) := by decide +kernel
    change 0≤∑ Q∈({∅,{0},{1},univ}:Finset (Finset (Fin 2))),blockFiberWeight sizes r Q
    rw [sum_insert distinct0,sum_insert distinct1,sum_insert distinct2,sum_singleton]
    simp [blockFiberWeight,Fin.sum_univ_two]
    have c0 := positive 0
    have c1 := positive 1
    omega
  have eqSum := sum_sdiff (f:=blockFiberWeight sizes r) contained
  omega

/-- In any finite union-closed family, the union of two complete tied
blocks suffices for the cardinality-weighted inequality. -/
theorem cardinalityWeighted_two_tied_blocks
    (F : Finset (Finset V)) (U : Finset V)
    (blocks : Fin 2 → Finset V) (p : Fin 2 → V)
    (representative : ∀ i, p i∈blocks i)
    (pair : ∀ i j, i≠j → Disjoint (blocks i) (blocks j))
    (tied : ∀ A∈F, ∀ i, ∀ x∈blocks i, x∈A ↔ p i∈A)
    (anchor : (univ.biUnion blocks)∈F)
    (subU : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  refine cardinalityWeighted_block_fibers (by decide : 0<2) F U blocks p representative pair tied
    anchor subU hu _ (le_refl _) ?_
  intro r _ H full _
  exact blockFiber_two_bound (fun i => (blocks i).card)
    (fun i => card_pos.mpr ⟨p i,representative i⟩) r H full

#print axioms cardinalityWeighted_two_tied_blocks
end UnionClosedBoundary
