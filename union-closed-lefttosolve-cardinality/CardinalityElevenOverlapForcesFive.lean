import CardinalityElevenOverlapBonus
import CardinalitySixOutsideWeights

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxHeartbeats 5500000

/-- An eleven-point counterexample in the overlapping-triples case
must contain a disjoint five-element member. Without one, the weighted
compatibility bound on the other six points supplies at most 64 units
against a required 82, even before using negativity of the five scores. -/
theorem eleven_overlap_forces_disjoint_five
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V)
    (hU : U.card=11) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (subF : ∀ A∈F,A⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (co : ∀ x∈U,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card)
    (neg : ∀ i : Fin 5,score F (p i)<0) :
    ∃ A∈F,Disjoint A ((univ:Finset (Fin 5)).map p) ∧ A.card=5 := by
  classical
  let K := (univ : Finset (Fin 5)).map p
  let O := U\K
  let G := F.filter (fun A => Disjoint A K)
  by_contra! no
  have o6 : O.card=6 := by
    rw [show O=U\K from rfl,card_sdiff_of_subset sub,hU]
    simp
  have gSub (A : Finset V) (aG : A∈G) : A⊆O := by
    obtain ⟨aF,aD⟩ := mem_filter.mp aG
    intro x xA
    exact mem_sdiff.mpr ⟨subF _ aF xA,fun xK => Finset.disjoint_left.mp aD xA xK⟩
  have gClosed : ∀ A∈G,∀ B∈G,A∪B∈G := by
    intro A a B b
    obtain ⟨af,ad⟩ := mem_filter.mp a
    obtain ⟨bf,bd⟩ := mem_filter.mp b
    refine mem_filter.mpr ⟨hu _ af _ bf,Finset.disjoint_left.mpr ?_⟩
    intro x xAB xK
    rcases mem_union.mp xAB with xa|xb
    · exact Finset.disjoint_left.mp ad xa xK
    · exact Finset.disjoint_left.mp bd xb xK
  have gNo5 (A : Finset V) (aG : A∈G) : A.card≠5 :=
    no A (mem_filter.mp aG).1 (mem_filter.mp aG).2
  have upper := six_no_five_triples_quads_weight_on G O o6 gSub gClosed gNo5
  let R := G.filter (fun A => A.card=3 ∨ A.card=4)
  have eq : (∑ A∈G,elevenOverlapCost O A)=4*(∑ A∈R,(A.card:ℤ)) := by
    rw [mul_sum,show R=G.filter (fun A => A.card=3 ∨ A.card=4) from rfl]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro A aG
    by_cases aO : A=O
    · simp [elevenOverlapCost,aO,o6]
    have ac : A.card<6 := by
      have c := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨gSub _ aG,aO⟩)
      rwa [o6] at c
    by_cases ae : A.Nonempty
    · have min := hmin A (mem_filter.mp aG).1 ae
      have n5 := gNo5 A aG
      have e : A.card=3 ∨ A.card=4 := by omega
      simp [elevenOverlapCost,aO,n5,e]
    · have e := not_nonempty_iff_eq_empty.mp ae
      simp [elevenOverlapCost,e]
  have lifted : (∑ A∈R,(A.card:ℤ))≤16 := by
    exact_mod_cast upper
  have sumNeg : (∑ i : Fin 5,score F (p i))≤0 := by
    have h : 0≤∑ i : Fin 5,(-score F (p i)) :=
      sum_nonneg (fun i _ => by have q := neg i; omega)
    rw [sum_neg_distrib] at h
    omega
  have h := score_eleven_overlap_bonus F U p hU sub left right hu co hmin
  change (82:ℤ)≤(∑ i : Fin 5,score F (p i))+∑ A∈G,elevenOverlapCost O A at h
  rw [eq] at h
  omega

#print axioms eleven_overlap_forces_disjoint_five
end UnionClosedBoundary
