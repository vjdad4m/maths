import CardinalitySevenBandAtlas
import CardinalitySevenBandCert0
import CardinalitySevenBandCert1
import CardinalitySevenBandCert2
import CardinalitySevenBandCert3
import CardinalitySevenBandCert4
import CardinalitySevenBandCert5

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000

private theorem sevenBand_of_pattern
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sevenLargeShape)
    (p : MaskRewire 11) (pv : shapeOrbitValid sevenLargeShape p) (keep : rewireFn p (6 : Fin 11)=6)
    (i : Fin 6)
    (pat : (sevenLargeMasks F E.f).image (rewireMask p)=sevenNearUpper sevenBandBits[i.val]) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  have vp : shapeOrbitValid E.shape p := sh.symm ▸ pv
  rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 6 p vp keep
      _ pat _ (sevenNearFixed_values _) (sh.symm ▸ sevenBandCert0)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 6 p vp keep
      _ pat _ (sevenNearFixed_values _) (sh.symm ▸ sevenBandCert1)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 6 p vp keep
      _ pat _ (sevenNearFixed_values _) (sh.symm ▸ sevenBandCert2)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 6 p vp keep
      _ pat _ (sevenNearFixed_values _) (sh.symm ▸ sevenBandCert3)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 6 p vp keep
      _ pat _ (sevenNearFixed_values _) (sh.symm ▸ sevenBandCert4)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 6 p vp keep
      _ pat _ (sevenNearFixed_values _) (sh.symm ▸ sevenBandCert5)

theorem cardinalityWeighted_eleven_seven_band_deficit_normalized
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sevenLargeShape)
    (notOld : (-200:ℤ)<∑ a∈sevenLargeMasks F E.f,singletonMaskScore (5 : Fin 11) a)
    (deep : (∑ a∈sevenLargeMasks F E.f,singletonMaskScore (5 : Fin 11) a)≤ -194) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  let M := sevenLargeMasks F E.f
  let S := M.image (fun a => a%64)
  obtain ⟨lift,lim,cl,known,eq⟩ := sevenLarge_mask_quotient_model E hu sh
  have strong : (∑ a∈S,sevenUpperScore 5 a)≤ -194 := by
    calc
      _ = ∑ a∈M,singletonMaskScore (5 : Fin 11) a := eq (5 : Fin 6)
      _ ≤ -194 := deep
  have band : (-200:ℤ)<(∑ a∈S,sevenUpperScore 5 a) := by
    have w : (∑ a∈S,sevenUpperScore 5 a)=∑ a∈M,singletonMaskScore (5 : Fin 11) a := eq (5 : Fin 6)
    exact w.symm ▸ notOld
  obtain ⟨a,b,ord,toggle⟩ := sevenBand_toggle_cover (5 : Fin 6) S lim known strong
  have el : sevenBandEligible S := ⟨band,strong,known,cl⟩
  obtain ⟨r,rt,pv,keep,h⟩ := sevenBand_get ord (toggle ▸ el) (sevenBandCheck_all a b)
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
  have pat : M.image (rewireMask r.2.2)=sevenNearUpper sevenBandBits[r.2.1.val] := by
    rw [cp]
    exact h
  exact sevenBand_of_pattern E hsub hu hmin sh r.2.2 pv keep r.2.1 pat

#print axioms cardinalityWeighted_eleven_seven_band_deficit_normalized
end UnionClosedBoundary.FiniteMask
