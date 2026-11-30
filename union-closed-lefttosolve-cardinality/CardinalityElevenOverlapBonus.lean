import CardinalityOverlapCoatomCredit
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxHeartbeats 13000000

def elevenOverlapCost (O R : Finset V) : ℤ :=
  if R=O then 0 else 4*(R.card:ℤ) + if R.card=5 then 10 else 0

private def elevenOverlapBonus (R : Finset V) : ℤ :=
  if R=∅ then 22 else if R.card=5 then 10 else 0

/-- For two overlapping triples on eleven points, the empty outside
footprint contributes 22 units. The six coatom footprints of size five
each contribute a further ten units, before disjoint members are charged. -/
theorem score_eleven_overlap_bonus
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V)
    (hU : U.card=11) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (co : ∀ x∈U,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) :
    (82:ℤ)≤(∑ i : Fin 5,score F (p i))+
      ∑ A∈F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p)),
        elevenOverlapCost (U\((univ:Finset (Fin 5)).map p)) A := by
  classical
  let K := (univ : Finset (Fin 5)).map p
  let O := U\K
  let blocks : Fin 5 → Finset V := fun i => {p i}
  have lift (Q : Finset (Fin 5)) : Q.biUnion blocks=Q.map p := by
    ext w
    simp [blocks,mem_biUnion,eq_comm]
  have o6 : O.card=6 := by
    rw [show O=U\K from rfl,card_sdiff_of_subset sub,hU]
    simp
  have oN : O≠∅ := by intro h; rw [h] at o6; simp at o6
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
    topB hu (elevenOverlapCost O) elevenOverlapBonus ?_
  · let Fout := F.image (fun A => A\K)
    have g : (∑ R∈Fout,elevenOverlapBonus R)≤
        (∑ i : Fin 5,score F (p i))+
          ∑ A∈F.filter (fun A => Disjoint A K),elevenOverlapCost O A := by
      simpa only [lift] using good
    have inc : insert ∅ (O.powersetCard 5)⊆Fout := by
      intro R r
      rcases mem_insert.mp r with rfl|r
      · exact mem_image.mpr ⟨K,top,by simp⟩
      have rO := (mem_powersetCard.mp r).1
      have r5 := (mem_powersetCard.mp r).2
      have witness : ∃ w∈O,w∉R := by
        by_contra! no
        have eq := rO.antisymm no
        rw [eq,o6] at r5
        omega
      obtain ⟨w,wo,wR⟩ := witness
      have rE : R⊆O.erase w := fun x xR => mem_erase.mpr
        ⟨fun h => wR (h ▸ xR),rO xR⟩
      have eq : R=O.erase w := eq_of_subset_of_card_le rE (by simp [card_erase_of_mem wo,o6,r5])
      refine mem_image.mpr ⟨U.erase w,co w (mem_sdiff.mp wo).1,?_⟩
      rw [eq]
      ext q
      simp [O,and_assoc]
    have calc0 : (∑ R∈insert ∅ (O.powersetCard 5),elevenOverlapBonus R)=82 := by
      rw [sum_insert (by simp [mem_powersetCard])]
      have val (R : Finset V) (r : R∈O.powersetCard 5) : elevenOverlapBonus R=10 := by
        have r5 := (mem_powersetCard.mp r).2
        have h : R≠∅ := by intro p; rw [p] at r5; simp at r5
        simp [elevenOverlapBonus,h,r5]
      rw [sum_congr rfl val, sum_const]
      norm_num [elevenOverlapBonus,card_powersetCard,o6]
    have le := sum_le_sum_of_subset_of_nonneg inc (fun R _ _ => show (0:ℤ)≤elevenOverlapBonus R from by
      by_cases e : R=∅ <;> by_cases f : R.card=5 <;> simp [elevenOverlapBonus,e,f]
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
      simpa [elevenOverlapBonus,elevenOverlapCost,no,eh,blocks] using e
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
      simpa [elevenOverlapBonus,elevenOverlapCost,large,oN,o6,eh,blocks] using e
  by_cases r5 : R.card=5
  · by_cases eh : (∅:Finset (Fin 5))∈H
    · have e := overlap_fiber_disjoint_credit R.card H t cl stable
      simpa [elevenOverlapBonus,elevenOverlapCost,zero,r5,large,eh,blocks] using e
    · have e := overlap_fiber_no_empty_gain R.card H t cl stable eh
      simpa [elevenOverlapBonus,elevenOverlapCost,zero,r5,large,eh,blocks] using e
  have e := overlap_fiber_disjoint_credit R.card H t cl stable
  by_cases eh : (∅:Finset (Fin 5))∈H <;>
    simpa [elevenOverlapBonus,elevenOverlapCost,zero,r5,large,eh,blocks] using e

/-- A counterexample in the overlapping-triples case needs at least
three proper nonempty members disjoint from the five-point anchor. -/
theorem eleven_overlap_requires_three_disjoint
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V)
    (hU : U.card=11) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (subF : ∀ A∈F,A⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (co : ∀ x∈U,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card)
    (neg : ∀ i : Fin 5,score F (p i)<0) :
    3≤(F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
      A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p))).card ∧
    ((F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
      A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p))).card=3 →
    ∀ A∈F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
      A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p)), A.card=5) := by
  classical
  let K := (univ : Finset (Fin 5)).map p
  let O := U\K
  let G := F.filter (fun A => Disjoint A K)
  let P := F.filter (fun A => Disjoint A K ∧ A.Nonempty ∧ A≠O)
  change 3≤P.card ∧ (P.card=3 → ∀ A∈P, A.card=5)
  have o6 : O.card=6 := by
    rw [show O=U\K from rfl,card_sdiff_of_subset sub,hU]
    simp
  have choose : P⊆G := fun A aP => mem_filter.mpr ⟨(mem_filter.mp aP).1,(mem_filter.mp aP).2.1⟩
  have z : (∑ A∈P,elevenOverlapCost O A)=∑ A∈G,elevenOverlapCost O A := by
    apply sum_subset choose
    intro A aG aN
    have ⟨aF,aD⟩ := mem_filter.mp aG
    by_cases e : A=O
    · simp [elevenOverlapCost,e]
    have ae : A=∅ := by
      by_contra! non
      exact aN (mem_filter.mpr ⟨aF,aD,non,e⟩)
    simp [elevenOverlapCost,ae]
  have capped (A : Finset V) (aP : A∈P) :
      elevenOverlapCost O A≤if A.card=5 then 30 else 16 := by
    obtain ⟨aF,aD,_,ne⟩ := mem_filter.mp aP
    have subO : A⊆O := fun x xA => mem_sdiff.mpr
      ⟨subF _ aF xA,fun xK => Finset.disjoint_left.mp aD xA xK⟩
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subO,ne⟩)
    rw [o6] at lt
    by_cases e : A.card=5
    · simp [elevenOverlapCost,ne,e]
    · simp [elevenOverlapCost,ne,e]
      omega
  have each (A : Finset V) (aP : A∈P) : elevenOverlapCost O A≤30 := by
    have b := capped A aP
    split at b <;> omega
  have bound : (∑ A∈P,elevenOverlapCost O A)≤30*(P.card:ℤ) := by
    have vals : (∑ A∈P,elevenOverlapCost O A)≤∑ _∈P,(30:ℤ) := sum_le_sum each
    simpa [mul_comm] using vals
  have sumNeg : (∑ i : Fin 5,score F (p i))≤ -5 := by
    have p : (∑ i : Fin 5,score F (p i))≤∑ _ : Fin 5,(-1:ℤ) :=
      sum_le_sum (fun i _ => by have q := neg i; omega)
    simpa using p
  have main := score_eleven_overlap_bonus F U p hU sub left right hu co hmin
  change (82:ℤ)≤(∑ i : Fin 5,score F (p i))+(∑ A∈G,elevenOverlapCost O A) at main
  rw [←z] at main
  constructor
  · omega
  intro three A aP
  by_contra! ne
  have get : elevenOverlapCost O A≤16 := by simpa [ne] using capped A aP
  have rest : (∑ B∈P.erase A,elevenOverlapCost O B)≤60 := by
    calc
      _ ≤ ∑ _∈P.erase A,(30:ℤ) := sum_le_sum (fun B b => each B (mem_erase.mp b).2)
      _ = 60 := by simp [card_erase_of_mem aP,three]
  rw [←sum_erase_add _ _ aP] at main
  omega

#print axioms score_eleven_overlap_bonus
#print axioms eleven_overlap_requires_three_disjoint
end UnionClosedBoundary
