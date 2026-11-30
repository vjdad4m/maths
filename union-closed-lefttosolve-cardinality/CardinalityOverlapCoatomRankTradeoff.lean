import CardinalityOverlapGeneralBonus

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A lower bound on the rank-dependent score budget for any selection
of outside coatoms, provided the five anchor coatoms are present. -/
theorem overlap_selected_coatoms_disjoint_rank_tradeoff
    (F : Finset (Finset V)) (U W : Finset V) (p : Fin 5 ↪ V) (d : ℕ)
    (hU : U.card=5+d) (hd : 2≤d) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (subW : W⊆U\((univ : Finset (Fin 5)).map p))
    (subF : ∀ A∈F,A⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (anchorCo : ∀ i, U.erase (p i)∈F) (outsideCo : ∀ x∈W,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (neg : ∀ i : Fin 5,score F (p i)<0) :
    let P := F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
      A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p))
    let Q := P.filter (fun A => A.card=d-1)
    (27:ℤ)+(W.card:ℤ)*((d:ℤ)+4)≤
      4*((d:ℤ)-2)*(P.card:ℤ)+((d:ℤ)+8)*(Q.card:ℤ) := by
  classical
  let K := (univ : Finset (Fin 5)).map p
  let O := U\K
  let G := F.filter (fun A => Disjoint A K)
  let P := F.filter (fun A => Disjoint A K ∧ A.Nonempty ∧ A≠O)
  let Q := P.filter (fun A => A.card=d-1)
  change (27:ℤ)+(W.card:ℤ)*((d:ℤ)+4)≤
    4*((d:ℤ)-2)*(P.card:ℤ)+((d:ℤ)+8)*(Q.card:ℤ)
  have od : O.card=d := by
    rw [show O=U\K from rfl,card_sdiff_of_subset sub,hU]
    simp
  have choose : P⊆G := fun A aP => mem_filter.mpr ⟨(mem_filter.mp aP).1,(mem_filter.mp aP).2.1⟩
  have z : (∑ A∈P,overlapCoatomCost O A)=∑ A∈G,overlapCoatomCost O A := by
    apply sum_subset choose
    intro A aG aN
    have ⟨aF,aD⟩ := mem_filter.mp aG
    by_cases e : A=O
    · simp [overlapCoatomCost,e]
    have ae : A=∅ := by
      by_contra! non
      exact aN (mem_filter.mpr ⟨aF,aD,non,e⟩)
    simp [overlapCoatomCost,ae,od]
    omega
  have cap (A : Finset V) (aP : A∈P) :
      overlapCoatomCost O A ≤ 4*((d:ℤ)-2) + if A.card=d-1 then (d:ℤ)+8 else 0 := by
    obtain ⟨aF,aD,_,ne⟩ := mem_filter.mp aP
    have subO : A⊆O := fun x xA => mem_sdiff.mpr
      ⟨subF _ aF xA,fun xK => Finset.disjoint_left.mp aD xA xK⟩
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subO,ne⟩)
    rw [od] at lt
    by_cases e : A.card=d-1
    · simp only [overlapCoatomCost,if_neg ne,od,if_pos e]
      omega
    · simp only [overlapCoatomCost,if_neg ne,od,if_neg e,add_zero]
      omega
  have bound :
      (∑ A∈P,overlapCoatomCost O A)≤
        4*((d:ℤ)-2)*(P.card:ℤ)+((d:ℤ)+8)*(Q.card:ℤ) := by
    refine (sum_le_sum cap).trans_eq ?_
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const]
    change P.card • (4*((d:ℤ)-2)) + Q.card • ((d:ℤ)+8) =
      4*((d:ℤ)-2)*(P.card:ℤ)+((d:ℤ)+8)*(Q.card:ℤ)
    simp only [nsmul_eq_mul]
    ring
  have sumNeg : (∑ i : Fin 5,score F (p i))≤ -5 := by
    have h : (∑ i : Fin 5,score F (p i))≤∑ _ : Fin 5,(-1:ℤ) :=
      sum_le_sum (fun i _ => by have q := neg i; omega)
    simpa using h
  have main := score_overlap_selected_coatom_bonus F U W p d hU hd sub subW left right hu anchorCo outsideCo hmin
  change (22:ℤ)+(W.card:ℤ)*((d:ℤ)+4)≤(∑ i : Fin 5,score F (p i))+
    (∑ A∈G,overlapCoatomCost O A) at main
  rw [←z] at main
  omega

/-- Tradeoff between the total number of proper disjoint members and
the number of those members of the largest allowable rank. -/
theorem overlap_all_coatoms_disjoint_rank_tradeoff
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V) (d : ℕ)
    (hU : U.card=5+d) (hd : 2≤d) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (subF : ∀ A∈F,A⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (co : ∀ x∈U,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (neg : ∀ i : Fin 5,score F (p i)<0) :
    let P := F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
      A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p))
    let Q := P.filter (fun A => A.card=d-1)
    (27:ℤ)+(d:ℤ)*((d:ℤ)+4)≤
      4*((d:ℤ)-2)*(P.card:ℤ)+((d:ℤ)+8)*(Q.card:ℤ) := by
  have od : (U\((univ : Finset (Fin 5)).map p)).card=d := by
    rw [card_sdiff_of_subset sub,hU]
    simp
  have h := overlap_selected_coatoms_disjoint_rank_tradeoff F U
    (U\((univ : Finset (Fin 5)).map p)) p d
    hU hd sub (subset_refl _) subF left right hu
    (fun i => co _ (sub (mem_map.mpr ⟨i,mem_univ _,rfl⟩)))
    (fun x xO => co x (mem_sdiff.mp xO).1) hmin neg
  dsimp only at h ⊢
  rw [od] at h
  exact h

#print axioms overlap_selected_coatoms_disjoint_rank_tradeoff
#print axioms overlap_all_coatoms_disjoint_rank_tradeoff
end UnionClosedBoundary
