import CardinalityTwelveSixThreeSingletonPeripheralAndOneTriplePeripheral

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask

/-- The twelve-point omission profile specified by the explicit class-and-peripheral list satisfies the cardinality-weighted inequality. -/
theorem cardinalityWeighted_twelve_six_three_singleton_peripheral_and_one_triple_peripheral {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V) (E : OmissionShapeEncoding 12 F U)
    (he : E.shape=cardinalityTwelveSixThreeSingletonPeripheralAndOneTriplePeripheralShape)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases small : ∃ A∈F, A.Nonempty ∧ A.card≤2
  · obtain ⟨A,hA,hAN,h2⟩ := small
    have pos := card_pos.mpr hAN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro D hD
      simpa using (mem_filter.mp hD).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin : ∀ A∈F, A.Nonempty → 3≤A.card := by
    intro A ha hn
    by_contra! h
    exact small ⟨A,ha,hn,by omega⟩
  exact cardinalityTwelveSixThreeSingletonPeripheralAndOneTriplePeripheralSound E hsub hu hmin he

#print axioms cardinalityWeighted_twelve_six_three_singleton_peripheral_and_one_triple_peripheral
end UnionClosedBoundary.FiniteMask
