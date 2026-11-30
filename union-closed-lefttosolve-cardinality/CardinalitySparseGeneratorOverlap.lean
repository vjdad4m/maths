import CardinalityPrivateGeneratorWitness

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem card_finite_union_le_sum {I : Type*} (S : Finset I) (g : I→Finset V) :
    (S.biUnion g).card≤∑ i∈S,(g i).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S no ih =>
    rw [biUnion_insert,sum_insert no]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- If the sum of a generator's overlaps with the others is smaller
than its size, it has a private point. -/
theorem generator_private_point_of_overlap_budget
    (H : Finset (Finset V)) (B : Finset V)
    (budget : (∑ C∈H.erase B,(B∩C).card)<B.card) :
    ∃ x∈B,∀ C∈H,C≠B → x∉C := by
  classical
  let R := (H.erase B).biUnion (fun C => B∩C)
  have rSize : R.card<B.card :=
    (card_finite_union_le_sum _ _).trans_lt budget
  have no : ¬B⊆R := fun le => (not_lt_of_ge (card_le_card le)) rSize
  change ¬∀ y∈B,y∈R at no
  push Not at no
  obtain ⟨x,xB,xNot⟩ := no
  refine ⟨x,xB,?_⟩
  intro C cH cB xC
  exact xNot (mem_biUnion.mpr ⟨C,mem_erase.mpr ⟨cB,cH⟩,mem_inter.mpr ⟨xB,xC⟩⟩)

/-- Sparse generator overlap makes every used point a weighted
witness, at any ground set size and with any generator cardinalities. -/
theorem all_used_points_weighted_for_sparse_generators
    (H : Finset (Finset V))
    (budget : ∀ B∈H, (∑ C∈H.erase B,(B∩C).card)<B.card)
    (x : V) (used : x∈H.biUnion id) :
    0≤score (generatedFamily H) x :=
  all_used_points_weighted_for_private_generators H
    (fun B b => generator_private_point_of_overlap_budget H B (budget B b)) x used

#print axioms generator_private_point_of_overlap_budget
#print axioms all_used_points_weighted_for_sparse_generators
end UnionClosedBoundary
