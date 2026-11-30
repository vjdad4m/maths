import CardinalityElevenSevenFrontier
import CardinalityElevenSevenBandDeficit

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

/-- Exactly seven ten-element members reduce to the large shape with
one to four negative optional upper scores, total nonnegative, and
no individual score below −193. -/
theorem cardinalityWeighted_eleven_seven_band_frontier
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11) (hsub : ∀ A∈F,A⊆U)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (seven : (F.filter (fun A => A.card=10)).card=7)
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card)
    (residual : ∀ E : OmissionShapeEncoding 11 F U, E.shape=sevenLargeShape →
      (∀ A∈F,A.Nonempty → 3≤A.card) →
      (0≤∑ i∈range 6,∑ a∈sevenLargeMasks F E.f,singletonMaskScore (sevenLargeIndex i) a) →
      1≤(sevenNegativeOptional E).card → (sevenNegativeOptional E).card≤4 →
      (∀ i : Fin 6, (-193:ℤ)≤∑ a∈sevenLargeMasks F E.f,singletonMaskScore (sevenLargeIndex i.val) a) →
      ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈F.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  apply cardinalityWeighted_eleven_seven_reduce_to_mixed F U htop hU hsub hu seven small
  intro E sh hmin total atLeast atMost
  by_cases existsDeep : ∃ i : Fin 6,
      (∑ a∈sevenLargeMasks F E.f,singletonMaskScore (sevenLargeIndex i.val) a)≤ -194
  · obtain ⟨i,low⟩ := existsDeep
    exact cardinalityWeighted_eleven_seven_extended_deficit E hsub hu hmin sh i low
  apply residual E sh hmin total atLeast atMost
  intro i
  have high : ¬(∑ a∈sevenLargeMasks F E.f,singletonMaskScore (sevenLargeIndex i.val) a)≤ -194 :=
    fun low => existsDeep ⟨i,low⟩
  omega

#print axioms cardinalityWeighted_eleven_seven_band_frontier
end UnionClosedBoundary.FiniteMask
