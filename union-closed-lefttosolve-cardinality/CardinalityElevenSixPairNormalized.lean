import CardinalitySixPairRoutes
import CardinalitySixLargeQuotient
import CardinalitySixPairFlat0
import CardinalitySixPairFlat2
import CardinalitySixPairFlat4
import CardinalitySixPairBound1At3
import CardinalitySixPairBound1At4
import CardinalitySixPairBound3At3
import CardinalitySixPairBound3At4
import CardinalitySixPairBound5At3
import CardinalitySixPairBound5At4
import CardinalitySixPairBound6At3
import CardinalitySixPairBound6At4
import CardinalitySixPairBound7At3
import CardinalitySixPairBound7At4
import CardinalitySixPairBound8At3
import CardinalitySixPairBound8At4

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000

private theorem sixPair_negative1 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3903388927,singletonMaskScore j a)<0 → j=3∨j=4 := by decide +kernel
private theorem sixPair_negative3 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3903519999,singletonMaskScore j a)<0 → j=3∨j=4 := by decide +kernel
private theorem sixPair_negative5 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3907579647,singletonMaskScore j a)<0 → j=3∨j=4 := by decide +kernel
private theorem sixPair_negative6 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3907583743,singletonMaskScore j a)<0 → j=3∨j=4 := by decide +kernel
private theorem sixPair_negative7 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3907710207,singletonMaskScore j a)<0 → j=3∨j=4 := by decide +kernel
private theorem sixPair_negative8 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3907714303,singletonMaskScore j a)<0 → j=3∨j=4 := by decide +kernel

private theorem sixPair_of_pattern
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sixLargeShape)
    (p : MaskRewire 11) (pv : shapeOrbitValid sixLargeShape p) (keep : rewireFn p (5 : Fin 11)=5)
    (i : Fin 9)
    (pat : ((F.image E.f).filter (fun a => a.testBit 5=true)).image (rewireMask p)=
      sixTripleUpper sixPairPatternBits[i.val])
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  have vp : shapeOrbitValid E.shape p := sh.symm ▸ pv
  rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairCert0)
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=3∨j=4 := sixPair_negative1 j neg
    rcases q with rfl|rfl
    · exact sh.symm ▸ sixPairBoundAt3_1WitnessCertified
    · exact sh.symm ▸ sixPairBoundAt4_1WitnessCertified
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairCert2)
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=3∨j=4 := sixPair_negative3 j neg
    rcases q with rfl|rfl
    · exact sh.symm ▸ sixPairBoundAt3_3WitnessCertified
    · exact sh.symm ▸ sixPairBoundAt4_3WitnessCertified
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairCert4)
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=3∨j=4 := sixPair_negative5 j neg
    rcases q with rfl|rfl
    · exact sh.symm ▸ sixPairBoundAt3_5WitnessCertified
    · exact sh.symm ▸ sixPairBoundAt4_5WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=3∨j=4 := sixPair_negative6 j neg
    rcases q with rfl|rfl
    · exact sh.symm ▸ sixPairBoundAt3_6WitnessCertified
    · exact sh.symm ▸ sixPairBoundAt4_6WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=3∨j=4 := sixPair_negative7 j neg
    rcases q with rfl|rfl
    · exact sh.symm ▸ sixPairBoundAt3_7WitnessCertified
    · exact sh.symm ▸ sixPairBoundAt4_7WitnessCertified
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=3∨j=4 := sixPair_negative8 j neg
    rcases q with rfl|rfl
    · exact sh.symm ▸ sixPairBoundAt3_8WitnessCertified
    · exact sh.symm ▸ sixPairBoundAt4_8WitnessCertified

/-- Two negative optional scores with total at most −63 are resolved
in the six-ten-set large shape, after putting them in slots 3 and 4. -/
theorem cardinalityWeighted_eleven_six_pair_deep_normalized
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sixLargeShape)
    (l : (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true),
       singletonMaskScore (3 : Fin 11) a)<0)
    (r : (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true),
       singletonMaskScore (4 : Fin 11) a)<0)
    (deep : (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true), singletonMaskScore (3 : Fin 11) a) +
      (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true), singletonMaskScore (4 : Fin 11) a)≤ -63)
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
  have f3 : (∑ a∈S,sixUpperScore 3 a)=
      ∑ a∈M,singletonMaskScore (3 : Fin 11) a := eq (3 : Fin 5)
  have f4 : (∑ a∈S,sixUpperScore 4 a)=
      ∑ a∈M,singletonMaskScore (4 : Fin 11) a := eq (4 : Fin 5)
  have n3 : (∑ a∈S,sixUpperScore 3 a)<0 := f3.symm ▸ l
  have n4 : (∑ a∈S,sixUpperScore 4 a)<0 := f4.symm ▸ r
  have strong : (∑ a∈S,sixPairCredit a)≤ -63 := by
    unfold sixPairCredit
    rw [sum_add_distrib,f3,f4]
    exact deep
  obtain ⟨base,dom,_⟩ := sixPair_deep_structure S lim known (by omega)
  obtain ⟨u,uL,v,vR,wing⟩ := sixPair_wing_cover S cl base dom
  have el : sixPairEligible S := ⟨strong,n3,n4,cl⟩
  obtain ⟨t,tL,ts⟩ := sixPairHasRoute_all u v uL vR (wing ▸ el)
  have bits : S=sixPairNat t.1 := wing.trans ts
  have cp : M=sixTripleUpper t.1 := by
    ext a
    constructor
    · intro aM
      have low := Nat.mod_lt a (by decide : 0<32)
      have aS : a%32∈S := mem_image_of_mem _ aM
      have m : a%32∈sixPairNat t.1 := bits ▸ aS
      have bit : t.1.testBit (a%32)=true := (mem_filter.mp m).2
      exact mem_image.mpr ⟨a%32,mem_filter.mpr ⟨mem_range.mpr low,bit⟩,(lift a aM).symm⟩
    · intro ab
      obtain ⟨q,qI,rfl⟩ := mem_image.mp ab
      have qS : q∈S := bits.symm ▸ qI
      obtain ⟨a,aM,aq⟩ := mem_image.mp qS
      have ap := (lift a aM).trans (congrArg (fun k => 2016+k) aq)
      exact ap ▸ aM
  obtain ⟨pv,keep,h⟩ := sixPair_route_sound t tL
  have pat : M.image (rewireMask t.2.2)=sixTripleUpper sixPairPatternBits[t.2.1.val] := by
    rw [cp]
    exact h
  exact sixPair_of_pattern E htop hU hsub hu hmin sh t.2.2 pv keep t.2.1 pat small

#print axioms cardinalityWeighted_eleven_six_pair_deep_normalized
end UnionClosedBoundary.FiniteMask
