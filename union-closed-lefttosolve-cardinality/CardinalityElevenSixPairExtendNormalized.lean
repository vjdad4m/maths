import CardinalitySixPairExtendRoutes
import CardinalitySixLargeQuotient
import CardinalitySixPairExtendFlat0
import CardinalitySixPairExtendFlat1
import CardinalitySixPairExtendFlat3
import CardinalitySixPairExtendFlat4
import CardinalitySixPairExtendFlat5
import CardinalitySixPairExtendFlat6
import CardinalitySixPairExtendFlat7
import CardinalitySixPairExtendFlat8
import CardinalitySixPairExtendFlat9
import CardinalitySixPairExtendFlat10
import CardinalitySixPairExtendFlat11
import CardinalitySixPairExtendFlat12
import CardinalitySixPairExtendFlat13
import CardinalitySixPairExtendFlat14
import CardinalitySixPairExtendFlat15
import CardinalitySixPairExtendFlat16
import CardinalitySixPairExtendFlat17
import CardinalitySixPairExtendFlat18
import CardinalitySixPairExtendFlat19
import CardinalitySixPairExtendFlat20
import CardinalitySixPairExtendFlat21
import CardinalitySixPairExtendFlat22
import CardinalitySixPairExtendBound2At3
import CardinalitySixPairExtendBound2At4

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000

private theorem sixPairExtend_negative2 : ∀ j : Fin 11,
    (∑ a∈sixTripleUpper 3903507711,singletonMaskScore j a)<0 → j=3∨j=4 := by decide +kernel

private theorem sixPairExtend_of_pattern
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sixLargeShape)
    (p : MaskRewire 11) (pv : shapeOrbitValid sixLargeShape p) (keep : rewireFn p (5 : Fin 11)=5)
    (i : Fin 23)
    (pat : ((F.image E.f).filter (fun a => a.testBit 5=true)).image (rewireMask p)=
      sixTripleUpper sixPairExtendPatternBits[i.val])
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  have vp : shapeOrbitValid E.shape p := sh.symm ▸ pv
  rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15∨i=16∨i=17∨i=18∨i=19∨i=20∨i=21∨i=22 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert0)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert1)
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have q : j=3∨j=4 := sixPairExtend_negative2 j neg
    rcases q with rfl|rfl
    · exact sh.symm ▸ sixPairExtendBoundAt3_2WitnessCertified
    · exact sh.symm ▸ sixPairExtendBoundAt4_2WitnessCertified
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert3)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert4)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert5)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert6)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert7)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert8)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert9)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert10)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert11)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert12)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert13)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert14)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert15)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert16)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert17)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert18)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert19)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert20)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert21)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixPairExtendCert22)

/-- Two negative optional scores with total between −62 and −57 are resolved
in the six-ten-set large shape, after putting them in slots 3 and 4. -/
theorem cardinalityWeighted_eleven_six_pair_extended_normalized
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sixLargeShape)
    (l : (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true),
       singletonMaskScore (3 : Fin 11) a)<0)
    (r : (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true),
       singletonMaskScore (4 : Fin 11) a)<0)
    (notOld : (-63:ℤ) <
      (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true), singletonMaskScore (3 : Fin 11) a) +
      (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true), singletonMaskScore (4 : Fin 11) a))
    (deep : (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true), singletonMaskScore (3 : Fin 11) a) +
      (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true), singletonMaskScore (4 : Fin 11) a)≤ -57)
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
  have strong : (∑ a∈S,sixPairCredit a)≤ -57 := by
    unfold sixPairCredit
    rw [sum_add_distrib,f3,f4]
    exact deep
  have band : (-63:ℤ)<∑ a∈S,sixPairCredit a := by
    unfold sixPairCredit
    rw [sum_add_distrib,f3,f4]
    exact notOld
  obtain ⟨base,dom,_⟩ := sixPair_deep_structure S lim known (by omega)
  obtain ⟨u,uL,v,vR,wing⟩ := sixPair_wing_cover S cl base dom
  have el : sixPairExtendEligible S := ⟨band,strong,n3,n4,cl⟩
  obtain ⟨t,tL,ts⟩ := sixPairExtendHasRoute_all u v uL vR (wing ▸ el)
  have bits : S=sixPairExtendNat t.1 := wing.trans ts
  have cp : M=sixTripleUpper t.1 := by
    ext a
    constructor
    · intro aM
      have low := Nat.mod_lt a (by decide : 0<32)
      have aS : a%32∈S := mem_image_of_mem _ aM
      have m : a%32∈sixPairExtendNat t.1 := bits ▸ aS
      have bit : t.1.testBit (a%32)=true := (mem_filter.mp m).2
      exact mem_image.mpr ⟨a%32,mem_filter.mpr ⟨mem_range.mpr low,bit⟩,(lift a aM).symm⟩
    · intro ab
      obtain ⟨q,qI,rfl⟩ := mem_image.mp ab
      have qS : q∈S := bits.symm ▸ qI
      obtain ⟨a,aM,aq⟩ := mem_image.mp qS
      have ap := (lift a aM).trans (congrArg (fun k => 2016+k) aq)
      exact ap ▸ aM
  obtain ⟨pv,keep,h⟩ := sixPairExtend_route_sound t tL
  have pat : M.image (rewireMask t.2.2)=sixTripleUpper sixPairExtendPatternBits[t.2.1.val] := by
    rw [cp]
    exact h
  exact sixPairExtend_of_pattern E htop hU hsub hu hmin sh t.2.2 pv keep t.2.1 pat small

#print axioms cardinalityWeighted_eleven_six_pair_extended_normalized
end UnionClosedBoundary.FiniteMask
