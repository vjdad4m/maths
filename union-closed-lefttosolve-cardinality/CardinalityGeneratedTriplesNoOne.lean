import CardinalityGeneratedThreeLocal
import CardinalityTripleIntersectionStructure

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem generated_members_subset
    (H : Finset (Finset V)) (U : Finset V) (h : ∀ A∈H,A⊆U)
    (A : Finset V) (a : A∈generatedFamily H) : A⊆U := by
  intro x xA
  obtain ⟨B,b,xB⟩ := mem_biUnion.mp (generatedFamily_support a xA)
  exact h B b xB

/-- The cardinality-weighted inequality holds at arbitrary order for
the union closure of any nonempty triple system in which no two
generators intersect in exactly one point. -/
theorem generated_triples_no_one_has_witness
    (H : Finset (Finset V)) (nonempty : H.Nonempty)
    (allThree : ∀ A∈H,A.card=3)
    (avoid : ∀ A∈H,∀ B∈H,(A∩B).card≠1) :
    ∃ x : V, 0≤score (generatedFamily H) x := by
  classical
  obtain ⟨A,aH⟩ := nonempty
  obtain ⟨U,au,sep,kind⟩ := no_single_intersection_separating_block H allThree avoid A aH
  let W := (H.biUnion id)\U
  let G := H.filter (fun B => B⊆U)
  let J := H.filter (fun B => B⊆W)
  have uw : Disjoint U W := Finset.disjoint_left.mpr (fun _ xu xw => (mem_sdiff.mp xw).2 xu)
  have halves (B : Finset V) (b : B∈H) : B⊆U ∨ B⊆W := by
    rcases sep B b with dis|sub
    · refine Or.inr ?_
      intro x xB
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨B,b,xB⟩,fun u => Finset.disjoint_left.mp dis xB u⟩
    · exact Or.inl sub
  have fact : generatedFamily H=disjointFamilyProduct (generatedFamily G) (generatedFamily J) :=
    generatedFamily_disjoint_factors H U W uw halves
  have aG : A∈G := mem_filter.mpr ⟨aH,au⟩
  have gU (B : Finset V) (bG : B∈G) : B⊆U := (mem_filter.mp bG).2
  have jW (B : Finset V) (bJ : B∈J) : B⊆W := (mem_filter.mp bJ).2
  have g3 (B : Finset V) (bG : B∈G) : B.card=3 := allThree B (mem_filter.mp bG).1
  have aN : A.Nonempty := card_pos.mp (by rw [allThree _ aH]; decide)
  have transferCommon (x : V) (xu : x∈U) (common : ∀ B∈G,x∈B) : 0≤score (generatedFamily H) x := by
    rw [fact]
    exact score_nonnegative_product_of_common_point _ _ U W uw
      (generated_members_subset G U gU) (generated_members_subset J W jW) x xu
      (generatedFamily_common_point G x common) ⟨A,generatedFamily_contains aG,aN⟩
  rcases kind with u3|u4|⟨K,k2,book⟩
  · obtain ⟨x,xa⟩ := aN
    refine ⟨x,transferCommon x (au xa) ?_⟩
    intro B b
    have e : B=U := eq_of_subset_of_card_le (gU B b) (by rw [g3 B b,u3])
    exact e.symm ▸ au xa
  · obtain ⟨x,xU,weighted,ordinary⟩ := generated_three_in_four_has_double_witness G U u4
      g3 gU ⟨A,aG⟩
    refine ⟨x,?_⟩
    rw [fact]
    exact score_nonnegative_disjoint_family_product _ _ U W uw
      (generated_members_subset G U gU) (generated_members_subset J W jW)
      x xU weighted ordinary
  · obtain ⟨x,xK⟩ := card_pos.mp (show 0<K.card by rw [k2]; decide)
    refine ⟨x,transferCommon x (au (book A aH au xK)) ?_⟩
    intro B b
    exact book B (mem_filter.mp b).1 (gU B b) xK

theorem cardinalityWeighted_generated_triples_no_one
    (H : Finset (Finset V)) (nonempty : H.Nonempty)
    (allThree : ∀ A∈H,A.card=3)
    (avoid : ∀ A∈H,∀ B∈H,(A∩B).card≠1) :
    ∃ x : V, (∑ A∈(generatedFamily H).filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈(generatedFamily H).filter (fun A => x∈A), A.card := by
  obtain ⟨x,h⟩ := generated_triples_no_one_has_witness H nonempty allThree avoid
  exact ⟨x,(score_nonneg_iff _ _).mp h⟩

#print axioms cardinalityWeighted_generated_triples_no_one
end UnionClosedBoundary
