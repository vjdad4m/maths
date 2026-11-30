import CardinalityBlockFiberFourBound

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Let one block have size (cge2), and let the other three
blocks each be singletons. If their union belongs to the family
and at most (lfloor(c-1)/2floor) points lie outside it, the
cardinality-weighted inequality holds. The size of the whole
ground set need not be bounded by a constant. -/
theorem cardinalityWeighted_four_block_anchor
    (F : Finset (Finset V)) (U : Finset V) (blocks : Fin 4 → Finset V) (p : Fin 4 → V)
    (representative : ∀ i, p i∈blocks i)
    (pair : ∀ i j, i≠j → Disjoint (blocks i) (blocks j))
    (tied : ∀ A∈F,∀ i,∀ x∈blocks i,x∈A ↔ p i∈A)
    (anchor : (univ.biUnion blocks)∈F) (subU : ∀ A∈F,A⊆U)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (c2 : 2≤(blocks 0).card) (single : ∀ i≠(0:Fin 4),(blocks i).card=1)
    (ambient : 2*(U\univ.biUnion blocks).card+1≤(blocks 0).card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  refine cardinalityWeighted_block_fibers (by decide) F U blocks p representative pair tied
    anchor subU hu (U\univ.biUnion blocks).card le_rfl ?_
  intro r le H top cl
  have eq : (fun i => (blocks i).card)=fourFiberSizes (blocks 0).card := by
    funext i
    by_cases e : i=0
    · simp [e,fourFiberSizes]
    · simp [fourFiberSizes,e,single i e]
  rw [eq]
  exact blockFiber_four_long _ _ c2 (by omega) H top cl

#print axioms cardinalityWeighted_four_block_anchor
end UnionClosedBoundary
