import CardinalityOverlapCoatomCredit
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxHeartbeats 13000000

def overlapCoatomCost (O R : Finset V) : ℤ :=
  if R=O then 0 else 4*(R.card:ℤ) + if R.card=O.card-1 then (R.card:ℤ)+5 else 0

private def overlapCoatomBonus (O R : Finset V) : ℤ :=
  if R=∅ then 22 else if R.card=O.card-1 then (R.card:ℤ)+5 else 0

/-- Five anchor coatoms and a chosen subfamily of outside coatoms give
a score bonus of 22 plus d+4 per selected outside point. -/
theorem score_overlap_selected_coatom_bonus
    (F : Finset (Finset V)) (U W : Finset V) (p : Fin 5 ↪ V) (d : ℕ)
    (hU : U.card=5+d) (hd : 2≤d) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (subW : W⊆U\((univ : Finset (Fin 5)).map p))
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (anchorCo : ∀ i, U.erase (p i)∈F) (outsideCo : ∀ x∈W,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) :
    (22:ℤ)+(W.card:ℤ)*((d:ℤ)+4)≤(∑ i : Fin 5,score F (p i))+
      ∑ A∈F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p)),
        overlapCoatomCost (U\((univ:Finset (Fin 5)).map p)) A := by
  classical
  let K := (univ : Finset (Fin 5)).map p
  let O := U\K
  let blocks : Fin 5 → Finset V := fun i => {p i}
  have lift (Q : Finset (Fin 5)) : Q.biUnion blocks=Q.map p := by
    ext w
    simp [blocks,mem_biUnion,eq_comm]
  have od : O.card=d := by
    rw [show O=U\K from rfl,card_sdiff_of_subset sub,hU]
    simp
  have zeroPred : 0 ≠ d - 1 := by omega
  have dPred : d ≠ d - 1 := by omega
  have oN : O≠∅ := by intro h; rw [h] at od; simp at od; omega
  have cover : overlapLeft∪overlapRight=(univ:Finset (Fin 5)) := by decide
  have top : K∈F := by
    rw [show K=(univ:Finset (Fin 5)).map p from rfl,←cover,map_union]
    exact hu _ left _ right
  have topB : (univ.biUnion blocks)∈F := by rw [lift]; exact top
  have good := sum_score_blocks_credit_bonus F blocks p
    (fun i => by simp [blocks])
    (by
      intro i j ne
      exact Finset.disjoint_singleton.mpr (fun e => ne (p.injective e)))
    (by
      intro A _ i w wm
      obtain rfl : w=p i := mem_singleton.mp wm
      rfl)
    topB hu (overlapCoatomCost O) (overlapCoatomBonus O) ?_
  · let Fout := F.image (fun A => A\K)
    have g : (∑ R∈Fout,overlapCoatomBonus O R)≤
        (∑ i : Fin 5,score F (p i))+
          ∑ A∈F.filter (fun A => Disjoint A K),overlapCoatomCost O A := by
      simpa only [lift] using good
    let C := W.image O.erase
    have cCard (R : Finset V) (r : R∈C) : R.card=d-1 := by
      obtain ⟨w,wW,rfl⟩ := mem_image.mp r
      rw [card_erase_of_mem (subW wW),od]
    have sizeC : C.card=W.card := by
      apply card_image_of_injOn
      intro w wW v _ ev
      by_contra! ne
      have a : w∈O.erase v := mem_erase.mpr ⟨ne,subW wW⟩
      have b : w∈O.erase w := ev.symm ▸ a
      exact (mem_erase.mp b).1 rfl
    have inc : insert ∅ C⊆Fout := by
      intro R r
      rcases mem_insert.mp r with rfl|r
      · exact mem_image.mpr ⟨K,top,by simp⟩
      obtain ⟨w,wW,rfl⟩ := mem_image.mp r
      refine mem_image.mpr ⟨U.erase w,outsideCo w wW,?_⟩
      ext q
      simp [O,and_assoc]
    have noEmptyC : (∅ : Finset V)∉C := by
      intro h
      exact zeroPred (by simpa using cCard ∅ h)
    have predCast : ((d-1 : ℕ):ℤ)=(d:ℤ)-1 := by omega
    have calc0 : (∑ R∈insert ∅ C,overlapCoatomBonus O R)=
        (22:ℤ)+(W.card:ℤ)*((d:ℤ)+4) := by
      rw [sum_insert noEmptyC]
      have val (R : Finset V) (r : R∈C) : overlapCoatomBonus O R=(d:ℤ)+4 := by
        have rPred := cCard R r
        have h : R≠∅ := by intro e; exact noEmptyC (e ▸ r)
        simp [overlapCoatomBonus,h,rPred,od,predCast]
        omega
      rw [sum_congr rfl val, sum_const,sizeC,nsmul_eq_mul]
      simp [overlapCoatomBonus]
    have le := sum_le_sum_of_subset_of_nonneg inc (fun R _ _ => show (0:ℤ)≤overlapCoatomBonus O R from by
      by_cases e : R=∅ <;> by_cases f : R.card=O.card-1 <;> simp [overlapCoatomBonus,e,f]; omega
      )
    rw [calc0] at le
    exact le.trans g
  intro R H _ t cl _ decode
  have stable (Q : Finset (Fin 5)) (q : Q∈H) :
      Q∪overlapLeft∈H ∧ Q∪overlapRight∈H := by
    have inF := (decode Q).mp q
    constructor
    · apply (decode _).mpr
      rw [lift,map_union,←union_assoc,←lift]
      exact hu _ inF _ left
    · apply (decode _).mpr
      rw [lift,map_union,←union_assoc,←lift]
      exact hu _ inF _ right
  by_cases zero : R=∅
  · have lt : overlapLeft∈H := (decode _).mpr (by rw [zero,empty_union,lift]; exact left)
    have rt : overlapRight∈H := (decode _).mpr (by rw [zero,empty_union,lift]; exact right)
    have min (A : Finset (Fin 5)) (a : A∈H) (hn : A.Nonempty) : 3≤A.card := by
      have aF := (decode A).mp a
      rw [zero,empty_union,lift] at aF
      simpa using hmin _ aF (show (A.map p).Nonempty from hn.map)
    have e := overlap_fiber_zero_gain H t lt rt min
    rw [zero]
    have no : (∅:Finset V)≠O := oN.symm
    by_cases eh : (∅:Finset (Fin 5))∈H <;>
      simpa [overlapCoatomBonus,overlapCoatomCost,no,od,zeroPred,eh,blocks] using e
  by_cases large : R=O
  · have localCoatom (Q : Finset (Fin 5)) (c : Q.card=4) : Q∈H := by
      have miss : ∃ i : Fin 5, i∉Q := by
        by_contra! h
        have e : Q=univ := eq_univ_of_forall h
        simp [e] at c
      obtain ⟨i,hi⟩ := miss
      have le : Q⊆univ.erase i := fun j jQ =>
        mem_erase.mpr ⟨fun ji => hi (ji ▸ jQ),mem_univ _⟩
      have eq : Q=univ.erase i := eq_of_subset_of_card_le le (by simp [c])
      apply (decode _).mpr
      rw [lift,eq,large]
      have identities : O∪(univ.erase i).map p=U.erase (p i) := by
        ext w
        simp only [mem_union,mem_sdiff,mem_map,mem_erase,mem_univ,true_and,O,K]
        constructor
        · rintro (⟨wU,notK⟩|⟨j,jne,rfl⟩)
          · exact ⟨fun e => notK ⟨i,e.symm⟩,wU⟩
          · exact ⟨fun e => jne.1 (p.injective e),sub (mem_map.mpr ⟨j,mem_univ _,rfl⟩)⟩
        · rintro ⟨ne,wU⟩
          by_cases k : ∃ a : Fin 5, p a=w
          · obtain ⟨j,rfl⟩ := k
            exact Or.inr ⟨j,⟨fun e => ne (congrArg p e),trivial⟩,rfl⟩
          · exact Or.inl ⟨wU,k⟩
      rw [identities]
      exact anchorCo i
    have e := overlap_fiber_coatoms R.card H t cl stable localCoatom
    by_cases eh : (∅:Finset (Fin 5))∈H <;>
      simpa [overlapCoatomBonus,overlapCoatomCost,large,oN,od,dPred,eh,blocks] using e
  by_cases rPred : R.card=O.card-1
  · by_cases eh : (∅:Finset (Fin 5))∈H
    · have e := overlap_fiber_disjoint_credit R.card H t cl stable
      simpa [overlapCoatomBonus,overlapCoatomCost,zero,rPred,large,eh,blocks] using e
    · have e := overlap_fiber_no_empty_gain R.card H t cl stable eh
      simpa [overlapCoatomBonus,overlapCoatomCost,zero,rPred,large,eh,blocks] using e
  have e := overlap_fiber_disjoint_credit R.card H t cl stable
  by_cases eh : (∅:Finset (Fin 5))∈H <;>
    simpa [overlapCoatomBonus,overlapCoatomCost,zero,rPred,large,eh,blocks] using e

/-- Two one-point-overlapping triples and all coatoms force a score bonus
on their five anchors. If the outside set has size `d ≥ 2`, its `d`
coatom footprints each supply `d+4`, and its empty footprint supplies 22,
before charging proper disjoint members. -/
theorem score_overlap_all_coatom_bonus
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V) (d : ℕ)
    (hU : U.card=5+d) (hd : 2≤d) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (co : ∀ x∈U,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) :
    (22:ℤ)+(d:ℤ)*((d:ℤ)+4)≤(∑ i : Fin 5,score F (p i))+
      ∑ A∈F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p)),
        overlapCoatomCost (U\((univ:Finset (Fin 5)).map p)) A := by
  have od : (U\((univ : Finset (Fin 5)).map p)).card=d := by
    rw [card_sdiff_of_subset sub,hU]
    simp
  have h := score_overlap_selected_coatom_bonus F U (U\((univ : Finset (Fin 5)).map p)) p d
    hU hd sub (subset_refl _) left right hu
    (fun i => co _ (sub (mem_map.mpr ⟨i,mem_univ _,rfl⟩)))
    (fun x xO => co x (mem_sdiff.mp xO).1) hmin
  rwa [od] at h

/-- For (d) points outside the overlapping triples, a counterexample
with all coatoms needs proper disjoint members numbering at least
((27+d(d+4))/(5d)) (rounded up). -/
theorem overlap_all_coatoms_disjoint_count
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V) (d : ℕ)
    (hU : U.card=5+d) (hd : 2≤d) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (subF : ∀ A∈F,A⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (co : ∀ x∈U,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (neg : ∀ i : Fin 5,score F (p i)<0) :
    (27:ℤ)+(d:ℤ)*((d:ℤ)+4)≤5*(d:ℤ)*
      ((F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
        A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p))).card:ℤ) := by
  classical
  let K := (univ : Finset (Fin 5)).map p
  let O := U\K
  let G := F.filter (fun A => Disjoint A K)
  let P := F.filter (fun A => Disjoint A K ∧ A.Nonempty ∧ A≠O)
  change (27:ℤ)+(d:ℤ)*((d:ℤ)+4)≤5*(d:ℤ)*(P.card:ℤ)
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
  have capped (A : Finset V) (aP : A∈P) : overlapCoatomCost O A≤5*(d:ℤ) := by
    obtain ⟨aF,aD,_,ne⟩ := mem_filter.mp aP
    have subO : A⊆O := fun x xA => mem_sdiff.mpr
      ⟨subF _ aF xA,fun xK => Finset.disjoint_left.mp aD xA xK⟩
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subO,ne⟩)
    rw [od] at lt
    by_cases e : A.card=O.card-1
    · simp only [overlapCoatomCost,if_neg ne,if_pos e]
      omega
    · simp only [overlapCoatomCost,if_neg ne,if_neg e,add_zero]
      omega
  have bound : (∑ A∈P,overlapCoatomCost O A)≤5*(d:ℤ)*(P.card:ℤ) := by
    calc
      _ ≤ ∑ _∈P,5*(d:ℤ) := sum_le_sum capped
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  have sumNeg : (∑ i : Fin 5,score F (p i))≤ -5 := by
    have h : (∑ i : Fin 5,score F (p i))≤∑ _ : Fin 5,(-1:ℤ) :=
      sum_le_sum (fun i _ => by have q := neg i; omega)
    simpa using h
  have main := score_overlap_all_coatom_bonus F U p d hU hd sub left right hu co hmin
  change (22:ℤ)+(d:ℤ)*((d:ℤ)+4)≤(∑ i : Fin 5,score F (p i))+
    (∑ A∈G,overlapCoatomCost O A) at main
  rw [←z] at main
  omega

#print axioms score_overlap_selected_coatom_bonus
#print axioms score_overlap_all_coatom_bonus
#print axioms overlap_all_coatoms_disjoint_count
end UnionClosedBoundary
