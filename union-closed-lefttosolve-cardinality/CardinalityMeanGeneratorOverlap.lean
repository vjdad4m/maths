import CardinalityGeneratedSharedPoint

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem card_union_family_le_sum {I : Type*} (S : Finset I) (g : I→Finset V) :
    (S.biUnion g).card≤∑ i∈S,(g i).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S no ih =>
    rw [biUnion_insert,sum_insert no]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem generator_contact_card_le_overlap_sum
    (H : Finset (Finset V)) (T : Finset V) :
    (T∩(H.erase T).biUnion id).card≤∑ A∈H.erase T,(T∩A).card := by
  have eq : T∩(H.erase T).biUnion id=(H.erase T).biUnion (fun A => T∩A) := by
    ext x
    constructor
    · intro h
      obtain ⟨tx,all⟩ := mem_inter.mp h
      obtain ⟨A,a,xa⟩ := mem_biUnion.mp all
      exact mem_biUnion.mpr ⟨A,a,mem_inter.mpr ⟨tx,xa⟩⟩
    · intro h
      obtain ⟨A,a,hh⟩ := mem_biUnion.mp h
      obtain ⟨tx,xa⟩ := mem_inter.mp hh
      exact mem_inter.mpr ⟨tx,mem_biUnion.mpr ⟨A,a,xa⟩⟩
  rw [eq]
  exact card_union_family_le_sum _ _

/-- A small average total overlap forces a one-contact generator.
In particular this handles linear generator forests of arbitrary
size, since each unordered adjacent pair then contributes two. -/
theorem generated_low_mean_overlap_has_double_witness
    (H : Finset (Finset V)) (nonemptyGenerators : ∀ A∈H,A.Nonempty)
    (mean : (∑ T∈H,∑ A∈H.erase T,(T∩A).card)<2*H.card) :
    ∃ x∈H.biUnion id, 0≤score (generatedFamily H) x ∧
      0≤∑ A∈generatedFamily H,if x∈A then (1:ℤ) else -1 := by
  classical
  obtain ⟨T,tH,l⟩ : ∃ T∈H, (∑ A∈H.erase T,(T∩A).card)≤1 := by
    by_contra! all
    have q : (∑ _∈H,(2:ℕ))≤∑ T∈H,∑ A∈H.erase T,(T∩A).card :=
      sum_le_sum (fun T t => by have h := all T t; omega)
    have e : (∑ _∈H,(2:ℕ))=2*H.card := by simp [mul_comm]
    rw [e] at q
    exact (not_lt_of_ge q) mean
  obtain ⟨x,t,w,o⟩ := generated_has_witness_of_at_most_one_contact H T tH
    (nonemptyGenerators T tH) ((generator_contact_card_le_overlap_sum H T).trans l)
  exact ⟨x,mem_biUnion.mpr ⟨T,tH,t⟩,w,o⟩

#print axioms generator_contact_card_le_overlap_sum
#print axioms generated_low_mean_overlap_has_double_witness
end UnionClosedBoundary
