import CardinalitySixDeepAtlas
import CardinalitySixLargeQuotient
import CardinalitySixDeepBound0At4
import CardinalitySixDeepBound1At4
import CardinalitySixDeepBound2At4
import CardinalitySixDeepBound3At4
import CardinalitySixDeepBound4At4
import CardinalitySixDeepBound5At4
import CardinalitySixDeepBound6At4
import CardinalitySixDeepBound7At4
import CardinalitySixDeepBound8At4
import CardinalitySixDeepBound9At4
import CardinalitySixDeepBound10At4
import CardinalitySixDeepBound11At4

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 45000
set_option maxHeartbeats 17500000

private theorem sixDeep_negative0 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3900768255,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative1 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3900768254,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative2 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3900767999,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative3 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3901292543,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative4 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3900767998,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative5 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3900767983,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative6 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3901292542,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative7 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3900763903,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative8 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3901292287,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative9 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3901292539,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative10 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3903389695,singletonMaskScore j a)<0 → j=4 := by decide +kernel
private theorem sixDeep_negative11 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3938516991,singletonMaskScore j a)<0 → j=4 := by decide +kernel

private theorem sixDeep_of_pattern
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sixLargeShape)
    (p : MaskRewire 11) (pv : shapeOrbitValid sixLargeShape p) (keep : rewireFn p (5 : Fin 11)=5)
    (i : Fin 12)
    (pat : ((F.image E.f).filter (fun a => a.testBit 5=true)).image (rewireMask p)=
      sixTripleUpper sixDeepPatternBits[i.val])
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  have vp : shapeOrbitValid E.shape p := sh.symm ▸ pv
  rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative0 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_0WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative1 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_1WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative2 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_2WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative3 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_3WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative4 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_4WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative5 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_5WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative6 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_6WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative7 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_7WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative8 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_8WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative9 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_9WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative10 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_10WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=4 := sixDeep_negative11 j neg
    subst j
    exact sh.symm ▸ sixDeepBoundAt4_11WitnessCertified

/-- Any counterexample in the six-ten-set large shape has optional
upper score greater than −73 at the normalized optional point. -/
theorem cardinalityWeighted_eleven_six_large_deep_normalized
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sixLargeShape)
    (deep : (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true),
       singletonMaskScore (4 : Fin 11) a)≤ -73)
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  let M := (F.image E.f).filter (fun a => a.testBit 5=true)
  let S := M.image (fun a => a%32)
  obtain ⟨lift,lim,cl,known,eq⟩ := sixLarge_quotient_model E hu sh
  have strong : (∑ a∈S,sixUpperScore 4 a)≤ -73 := by
    calc
      _ = ∑ a∈M,singletonMaskScore (4 : Fin 11) a := eq (4 : Fin 5)
      _ ≤ -73 := deep
  obtain ⟨a,b,toggle⟩ := sixDeep_toggle_cover S lim known strong
  have el : sixDeepEligible S := ⟨strong,known,cl⟩
  obtain ⟨r,rL,rt⟩ := sixDeepHasRoute_all a b (toggle ▸ el)
  have bits : S=sixDeepNat r.1 := toggle.trans rt
  have cp : M=sixTripleUpper r.1 := by
    ext a
    constructor
    · intro aM
      have low := Nat.mod_lt a (by decide : 0<32)
      have aS : a%32∈S := mem_image_of_mem _ aM
      have m : a%32∈sixDeepNat r.1 := bits ▸ aS
      have bit : r.1.testBit (a%32)=true := (mem_filter.mp m).2
      exact mem_image.mpr ⟨a%32,mem_filter.mpr ⟨mem_range.mpr low,bit⟩,(lift a aM).symm⟩
    · intro ab
      obtain ⟨q,qI,rfl⟩ := mem_image.mp ab
      have qS : q∈S := bits.symm ▸ qI
      obtain ⟨t,tM,tq⟩ := mem_image.mp qS
      have tEq := (lift t tM).trans (congrArg (fun a => 2016+a) tq)
      exact tEq ▸ tM
  obtain ⟨pv,keep,h⟩ := sixDeep_route_sound r rL
  have pat : M.image (rewireMask r.2.2)=sixTripleUpper sixDeepPatternBits[r.2.1.val] := by
    rw [cp]
    exact h
  exact sixDeep_of_pattern E htop hU hsub hu hmin sh r.2.2 pv keep r.2.1 pat small

#print axioms cardinalityWeighted_eleven_six_large_deep_normalized
end UnionClosedBoundary.FiniteMask
