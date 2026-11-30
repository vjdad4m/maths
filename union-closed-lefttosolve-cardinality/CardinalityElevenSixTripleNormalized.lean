import CardinalitySixTripleAtlas
import CardinalitySixTripleRoutes
import CardinalitySixLargeQuotient
import CardinalitySixTripleCert0
import CardinalitySixTripleCert1
import CardinalitySixTripleCert2
import CardinalitySixTripleCert3
import CardinalitySixTripleCert4
import CardinalitySixTripleCert5
import CardinalitySixTripleCert6
import CardinalitySixTripleCert7
import CardinalitySixTripleCert8
import CardinalitySixTripleCert9
import CardinalitySixTripleCert10
import CardinalitySixTripleCert11
import CardinalitySixTripleCert12
import CardinalitySixTripleCert13
import CardinalitySixTripleCert14
import CardinalitySixTripleBound15At2
import CardinalitySixTripleBound15At3
import CardinalitySixTripleBound15At4

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000

private theorem sixTripleLast_negative_slot : ∀ i : Fin 11,
    (∑ a∈sixTripleUpper 4008636143, singletonMaskScore i a)<0 → i=2∨i=3∨i=4 := by
  decide +kernel

theorem cardinalityWeighted_eleven_six_large_of_triple_pattern
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sixLargeShape)
    (p : MaskRewire 11) (pr : shapeOrbitValid sixLargeShape p) (keep : rewireFn p (5 : Fin 11)=5)
    (i : Fin 16)
    (pat : ((F.image E.f).filter (fun a => a.testBit 5=true)).image (rewireMask p)=
      sixTripleUpper sixTriplePatterns[i.val])
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  have vp : shapeOrbitValid E.shape p := sh.symm ▸ pr
  rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert0)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert1)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert2)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert3)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert4)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert5)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert6)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert7)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert8)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert9)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert10)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert11)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert12)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert13)
  · exact cardinalityWeighted_eleven_fixed_upper_ordinary E hsub hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) (sh.symm ▸ sixTripleCert14)
  · refine cardinalityWeighted_eleven_fixed_upper_witness E hsub htop hU hu hmin 5 p vp keep
      _ pat _ (sixTripleFixed_values _) small ?_
    intro j neg
    have z : j=2∨j=3∨j=4 := sixTripleLast_negative_slot j neg
    rcases z with rfl|rfl|rfl
    · exact sh.symm ▸ sixTripleBoundAt2_15WitnessCertified
    · exact sh.symm ▸ sixTripleBoundAt3_15WitnessCertified
    · exact sh.symm ▸ sixTripleBoundAt4_15WitnessCertified

/-- Every six-ten-set large shape whose last three optional scores are
negative is covered by one of the sixteen checked upper patterns. -/
theorem cardinalityWeighted_eleven_six_large_triple_normalized
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sixLargeShape)
    (neg : ∀ i : Fin 3, (∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true),
       singletonMaskScore (sixLargeSlot ⟨i.val+2, by omega⟩) a)<0)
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
  have nS (i : Fin 3) : (∑ a∈S, sixUpperScore (i.val+2) a)<0 := by
    rw [eq ⟨i.val+2,by omega⟩]
    exact neg i
  obtain ⟨b,bL,bS⟩ := sixTripleAtlas_covers S lim cl known nS
  have cp : M=sixTripleUpper b := by
    ext a
    constructor
    · intro aM
      have low := Nat.mod_lt a (by decide : 0<32)
      have aS : a%32∈S := mem_image_of_mem _ aM
      exact mem_image.mpr ⟨a%32,mem_filter.mpr ⟨mem_range.mpr low,(bS _ low).mp aS⟩,(lift a aM).symm⟩
    · intro ab
      obtain ⟨q,qI,rfl⟩ := mem_image.mp ab
      obtain ⟨ql,isBit⟩ := mem_filter.mp qI
      have qS := (bS q (mem_range.mp ql)).mpr isBit
      obtain ⟨t,tM,tq⟩ := mem_image.mp qS
      have tEq := (lift t tM).trans (congrArg (fun a => 2016+a) tq)
      exact tEq ▸ tM
  obtain ⟨r,rL,rb⟩ := List.mem_map.mp (sixTriple_route_raw.symm ▸ bL)
  obtain ⟨valid,keep,h⟩ := sixTriple_route_sound r rL
  have pat : M.image (rewireMask r.2.2)=sixTripleUpper sixTriplePatterns[r.2.1.val] := by
    rw [cp,←rb]
    exact h
  exact cardinalityWeighted_eleven_six_large_of_triple_pattern
    E htop hU hsub hu hmin sh r.2.2 valid keep r.2.1 pat small

#print axioms cardinalityWeighted_eleven_six_large_of_triple_pattern
#print axioms cardinalityWeighted_eleven_six_large_triple_normalized
end UnionClosedBoundary.FiniteMask
