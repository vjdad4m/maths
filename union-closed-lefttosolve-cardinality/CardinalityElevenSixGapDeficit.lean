import CardinalitySixUpperScoreGap
import CardinalityElevenSixDeepDeficit

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

/-- Upgrade the existing near-extreme full-family proof using the
absence of upper quotient scores −72 and −71. -/
theorem cardinalityWeighted_eleven_six_large_gap_deficit
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sixLargeShape)
    (i : Fin 5)
    (deep : (∑ a∈(F.image E.f).filter (fun q => q.testBit 5=true),
        singletonMaskScore (sixLargeSlot i) a)≤ -71)
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  let M := (F.image E.f).filter (fun a => a.testBit 5=true)
  let S := M.image (fun a => a%32)
  obtain ⟨_,lim,cl,known,eq⟩ := sixLarge_quotient_model E hu sh
  have same : (∑ a∈S,sixUpperScore i.val a)=
      ∑ a∈M,singletonMaskScore (sixLargeSlot i) a := eq i
  have low : (∑ a∈S,sixUpperScore i.val a)≤ -71 := same.symm ▸ deep
  have stronger := sixUpper_score_gap i S lim known cl low
  exact cardinalityWeighted_eleven_six_large_deep_deficit E htop hU hsub hu hmin sh i
    (same ▸ stronger) small

#print axioms cardinalityWeighted_eleven_six_large_gap_deficit
end UnionClosedBoundary.FiniteMask
