import CardinalityElevenSingleCutSafe
import CardinalityElevenSevenLargeBlock

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxHeartbeats 5000000

private theorem sevenUpper_core_bits :
    ∀ a : Fin 2048, allowsShape 11 sevenLargeShape a.val=true →
      a.val.testBit 6=true → ∀ i : Fin 11, 6≤i.val → a.val.testBit i.val=true := by
  decide +kernel

/-- The seven-ten-set large shape closes when each optional point
has a nonnegative upper score. Every mandatory point contributes
nonnegatively above the cut, so the general ten-point reduction applies. -/
theorem cardinalityWeighted_eleven_seven_large_safe_given_ten
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (sh : E.shape=sevenLargeShape)
    (safe : ∀ i∈range 6, 0≤∑ a∈sevenLargeMasks F E.f,
      singletonMaskScore (sevenLargeIndex i) a)
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  refine cardinalityWeighted_eleven_single_cut_safe_given_ten E htop hU hsub hu 6 ?_ small
  intro i _
  change 0≤∑ a∈sevenLargeMasks F E.f, singletonMaskScore i a
  by_cases il : i.val<6
  · have e : sevenLargeIndex i.val=i := Fin.ext (Nat.mod_eq_of_lt il)
    rw [←e]
    exact safe i.val (mem_range.mpr il)
  · apply sum_nonneg
    intro a am
    obtain ⟨im,ab⟩ := mem_filter.mp am
    obtain ⟨A,aF,rfl⟩ := mem_image.mp im
    have al : allowsShape 11 sevenLargeShape (E.f A)=true := sh ▸ E.allowed A aF
    have bt := sevenUpper_core_bits ⟨E.f A,E.bound A⟩ al ab i (by omega)
    change (E.f A).testBit i.val=true at bt
    simp [singletonMaskScore,bt]

#print axioms cardinalityWeighted_eleven_seven_large_safe_given_ten
end UnionClosedBoundary.FiniteMask
