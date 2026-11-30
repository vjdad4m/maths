import CardinalitySevenNearAtlas
import CardinalitySevenNearCert0
import CardinalitySevenNearCert1
import CardinalitySevenNearCert2
import CardinalitySevenNearCert3

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000

private theorem sevenNear_of_pattern
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sevenLargeShape)
    (p : MaskRewire 11) (pv : shapeOrbitValid sevenLargeShape p) (keep : rewireFn p (6 : Fin 11)=6)
    (i : Fin 4)
    (pat : (sevenLargeMasks F E.f).image (rewireMask p)=sevenNearUpper sevenNearBits[i.val]) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  have vp : shapeOrbitValid E.shape p := sh.symm ▸ pv
  rcases (show i=0∨i=1∨i=2∨i=3 by omega) with rfl|rfl|rfl|rfl
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 6 p vp keep
      _ pat _ (sevenNearFixed_values _) (sh.symm ▸ sevenNearCert0)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 6 p vp keep
      _ pat _ (sevenNearFixed_values _) (sh.symm ▸ sevenNearCert1)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 6 p vp keep
      _ pat _ (sevenNearFixed_values _) (sh.symm ▸ sevenNearCert2)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 6 p vp keep
      _ pat _ (sevenNearFixed_values _) (sh.symm ▸ sevenNearCert3)

theorem cardinalityWeighted_eleven_seven_near_deficit_normalized
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sevenLargeShape)
    (deep : (∑ a∈sevenLargeMasks F E.f,singletonMaskScore (5 : Fin 11) a)≤ -200) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  let M := sevenLargeMasks F E.f
  let S := M.image (fun a => a%64)
  obtain ⟨lift,lim,cl,known,eq⟩ := sevenLarge_mask_quotient_model E hu sh
  have strong : (∑ a∈S,sevenUpperScore 5 a)≤ -200 := by
    calc
      _ = ∑ a∈M,singletonMaskScore (5 : Fin 11) a := eq (5 : Fin 6)
      _ ≤ -200 := deep
  obtain ⟨a,toggle⟩ := sevenDeep_toggle_cover (5 : Fin 6) S lim known strong
  have el : sevenNearEligible S := ⟨strong,known,cl⟩
  obtain ⟨r,rL,rt⟩ := sevenNearHasRoute_all a (toggle ▸ el)
  have bits : S=sevenNearNatural r.1 := toggle.trans rt
  have cp : M=sevenNearUpper r.1 := by
    ext m
    constructor
    · intro mM
      have low := Nat.mod_lt m (by decide : 0<64)
      have mS : m%64∈S := mem_image_of_mem _ mM
      have q : m%64∈sevenNearNatural r.1 := bits ▸ mS
      exact mem_image.mpr ⟨m%64,q,(lift m mM).symm⟩
    · intro q
      obtain ⟨b,bI,rfl⟩ := mem_image.mp q
      have bS : b∈S := bits.symm ▸ bI
      obtain ⟨t,tM,tb⟩ := mem_image.mp bS
      have tEq := (lift t tM).trans (congrArg (fun a => 1984+a) tb)
      exact tEq ▸ tM
  obtain ⟨pv,keep,h⟩ := sevenNear_route_sound r rL
  have pat : M.image (rewireMask r.2.2)=sevenNearUpper sevenNearBits[r.2.1.val] := by
    rw [cp]
    exact h
  exact sevenNear_of_pattern E hsub hu hmin sh r.2.2 pv keep r.2.1 pat

#print axioms cardinalityWeighted_eleven_seven_near_deficit_normalized
end UnionClosedBoundary.FiniteMask
