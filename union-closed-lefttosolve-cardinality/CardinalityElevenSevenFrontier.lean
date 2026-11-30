import CardinalitySevenLargeQuotient
import CardinalitySevenUpperSymmetry
import CardinalitySevenExceptionClose
import CardinalityElevenSevenCompleteOutsideLarge
import CardinalityElevenSevenSafeCut

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 256

def sevenNegativeOptional {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) : Finset (Fin 6) :=
  univ.filter (fun i =>
    (∑ a∈sevenLargeMasks F E.f,singletonMaskScore (sevenLargeIndex i.val) a)<0)

private theorem five_slots (K : Finset (Fin 6)) (n : 5≤K.card) :
    ∃ a b c d e : Fin 6, a∈K ∧ b∈K ∧ c∈K ∧ d∈K ∧ e∈K ∧
      a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ a≠e ∧ b≠e ∧ c≠e ∧ d≠e := by
  obtain ⟨a,aK⟩ := card_pos.mp (by omega : 0<K.card)
  let L := K.erase a
  have ln : L.card=K.card-1 := card_erase_of_mem aK
  obtain ⟨b,bL⟩ := card_pos.mp (by omega : 0<L.card)
  let M := L.erase b
  have mn : M.card=L.card-1 := card_erase_of_mem bL
  obtain ⟨T,tm,card⟩ := exists_subset_card_eq (by omega : 3≤M.card)
  obtain ⟨c,d,e,cd,ce,de,T_eq⟩ := card_eq_three.mp card
  have mem (i : Fin 6) (h : i∈({c,d,e}:Finset (Fin 6))) :
      i≠a ∧ i≠b ∧ i∈K := by
    obtain ⟨ib,iL⟩ := mem_erase.mp (tm (T_eq.symm ▸ h))
    obtain ⟨ia,iK⟩ := mem_erase.mp iL
    exact ⟨ia,ib,iK⟩
  obtain ⟨ca,cb,cK⟩ := mem c (by simp)
  obtain ⟨da,db,dK⟩ := mem d (by simp)
  obtain ⟨ea,eb,eK⟩ := mem e (by simp)
  obtain ⟨ba,bK⟩ := mem_erase.mp bL
  exact ⟨a,b,c,d,e,aK,bK,cK,dK,eK,ba.symm,ca.symm,da.symm,cb.symm,db.symm,cd,
    ea.symm,eb.symm,ce,de⟩

/-- At most four optional scores can be negative in the actual family,
not merely in its synthetic upper quotient. -/
theorem sevenLarge_negative_card_le_four
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (sh : E.shape=sevenLargeShape) : (sevenNegativeOptional E).card≤4 := by
  obtain ⟨_,lim,cl,kn,eq⟩ := sevenLarge_mask_quotient_model E hu sh
  let S := (sevenLargeMasks F E.f).image (fun a => a%64)
  by_contra! tooMany
  obtain ⟨a,b,c,d,e,aN,bN,cN,dN,eN,ab,ac,ad,bc,bd,cd,ae,be,ce,de⟩ :=
    five_slots _ (by omega : 5≤(sevenNegativeOptional E).card)
  have inc : ({a,b,c,d,e}:Finset (Fin 6))⊆sevenNegativeOptional E := by
    intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact aN
    · exact bN
    · exact cN
    · exact dN
    · exact eN
  obtain ⟨i,im,s⟩ := sevenUpper_no_five_negative S lim cl kn a b c d e
    ab ac ad bc bd cd ae be ce de
  have w := (mem_filter.mp (inc im)).2
  have lifted : (∑ a∈S,sevenUpperScore i.val a)=
    ∑ a∈sevenLargeMasks F E.f,singletonMaskScore (sevenLargeIndex i.val) a := eq i
  linarith

/-- Exactly seven ten-element members reduce to the single large shape
with nonnegative total upper score and one to four negative optionals. -/
theorem cardinalityWeighted_eleven_seven_reduce_to_mixed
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
      ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈F.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  apply cardinalityWeighted_eleven_seven_reduce_to_large F U htop hU hsub hu seven
  intro E sh hmin
  by_cases neg : (∑ i∈range 6,∑ a∈sevenLargeMasks F E.f,singletonMaskScore (sevenLargeIndex i) a)<0
  · exact cardinalityWeighted_eleven_seven_large_negative_total E hsub hu hmin sh neg
  by_cases empty : (sevenNegativeOptional E).card=0
  · refine cardinalityWeighted_eleven_seven_large_safe_given_ten E htop hU hsub hu sh ?_ small
    intro i im
    by_contra! q
    let j : Fin 6 := ⟨i,mem_range.mp im⟩
    have jm : j∈sevenNegativeOptional E := mem_filter.mpr ⟨mem_univ _,q⟩
    have z := card_pos.mpr ⟨j,jm⟩
    omega
  exact residual E sh hmin (le_of_not_gt neg) (by omega)
    (sevenLarge_negative_card_le_four E hu sh)

#print axioms sevenLarge_negative_card_le_four
#print axioms cardinalityWeighted_eleven_seven_reduce_to_mixed
end UnionClosedBoundary.FiniteMask
