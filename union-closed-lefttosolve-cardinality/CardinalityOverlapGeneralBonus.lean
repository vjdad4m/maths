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
    have inc : insert ∅ (O.powersetCard (d-1))⊆Fout := by
      intro R r
      rcases mem_insert.mp r with rfl|r
      · exact mem_image.mpr ⟨K,top,by simp⟩
      have rO := (mem_powersetCard.mp r).1
      have rPred := (mem_powersetCard.mp r).2
      have witness : ∃ w∈O,w∉R := by
        by_contra! no
        have eq := rO.antisymm no
        rw [eq,od] at rPred
        omega
      obtain ⟨w,wo,wR⟩ := witness
      have rE : R⊆O.erase w := fun x xR => mem_erase.mpr
        ⟨fun h => wR (h ▸ xR),rO xR⟩
      have eq : R=O.erase w := eq_of_subset_of_card_le rE (by simp [card_erase_of_mem wo,od,rPred])
      refine mem_image.mpr ⟨U.erase w,co w (mem_sdiff.mp wo).1,?_⟩
      rw [eq]
      ext q
      simp [O,and_assoc]
    have cardSets : (O.powersetCard (d-1)).card=d := by
      rw [card_powersetCard,od]
      conv_lhs => congr; rw [show d=(d-1)+1 by omega]
      rw [Nat.choose_succ_self_right]
      omega
    have predCast : ((d-1 : ℕ):ℤ)=(d:ℤ)-1 := by omega
    have calc0 : (∑ R∈insert ∅ (O.powersetCard (d-1)),overlapCoatomBonus O R)=
        (22:ℤ)+(d:ℤ)*((d:ℤ)+4) := by
      rw [sum_insert (by simp [mem_powersetCard,zeroPred])]
      have val (R : Finset V) (r : R∈O.powersetCard (d-1)) :
          overlapCoatomBonus O R=(d:ℤ)+4 := by
        have rPred := (mem_powersetCard.mp r).2
        have h : R≠∅ := by intro e; subst R; simp at rPred; omega
        simp [overlapCoatomBonus,h,rPred,od,predCast]
        omega
      rw [sum_congr rfl val, sum_const,cardSets,nsmul_eq_mul]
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
      exact co _ (sub (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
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

#print axioms score_overlap_all_coatom_bonus
#print axioms overlap_all_coatoms_disjoint_count
end UnionClosedBoundary
