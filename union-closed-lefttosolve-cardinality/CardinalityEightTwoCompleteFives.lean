import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- On eight points, two distinct five-sets cannot both carry all their
quartics if there are only two five-sets and at most one six-set. -/
theorem eight_two_fives_some_incomplete
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h5 : (F.filter (fun A => A.card = 5)).card = 2)
    (h6 : (F.filter (fun A => A.card = 6)).card ≤ 1) :
    ∃ W ∈ F, W.card = 5 ∧
      (F.filter (fun A => A.card = 4 ∧ A ⊆ W)).card ≤ 4 := by
  classical
  by_contra! hn
  have full (W : Finset V) (hW : W ∈ F) (hW5 : W.card = 5) :
      ∀ A ⊆ W, A.card = 4 → A ∈ F := by
    let I := F.filter (fun A => A.card = 4 ∧ A ⊆ W)
    have hs : I ⊆ W.powersetCard 4 := fun A hA => by
      obtain ⟨_,hc,ht⟩ := mem_filter.mp hA
      exact mem_powersetCard.mpr ⟨ht,hc⟩
    have hI : 5 ≤ I.card := by have h := hn W hW hW5; change 4 < I.card at h; omega
    have hEq : I = W.powersetCard 4 := eq_of_subset_of_card_le hs (by rw [card_powersetCard,hW5]; exact hI)
    intro A hA hc
    exact (mem_filter.mp (hEq.symm ▸ mem_powersetCard.mpr ⟨hA,hc⟩)).1
  let Fs := F.filter (fun A => A.card = 5)
  obtain ⟨A,hA,B,hB,hne,hFs⟩ : ∃ A ∈ Fs, ∃ B ∈ Fs, A ≠ B ∧ Fs = {A,B} := by
    obtain ⟨A,B,hne,hEq⟩ := card_eq_two.mp h5
    change Fs = {A,B} at hEq
    exact ⟨A,by rw [hEq]; simp,B,by rw [hEq]; simp,hne,hEq⟩
  obtain ⟨hAF,hA5⟩ := mem_filter.mp hA
  obtain ⟨hBF,hB5⟩ := mem_filter.mp hB
  have hAD : (A \ B).Nonempty := by
    have hn : ¬ A ⊆ B := fun h => hne (eq_of_subset_of_card_le h (by omega))
    obtain ⟨a,ha,hna⟩ := not_subset.mp hn
    exact ⟨a,mem_sdiff.mpr ⟨ha,hna⟩⟩
  have hBD : (B \ A).Nonempty := by
    have hn : ¬ B ⊆ A := fun h => hne (eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨a,ha,hna⟩ := not_subset.mp hn
    exact ⟨a,mem_sdiff.mpr ⟨ha,hna⟩⟩
  have hinc := card_union_add_card_inter A B
  have hmax := card_le_card (union_subset (hsub A hAF) (hsub B hBF))
  rw [hU] at hmax
  by_cases hI3 : 3 ≤ (A ∩ B).card
  · obtain ⟨I,hI,hi3⟩ := exists_subset_card_eq hI3
    obtain ⟨a,ha⟩ := hAD
    obtain ⟨b,hb⟩ := hBD
    obtain ⟨haA,haB⟩ := mem_sdiff.mp ha
    obtain ⟨hbB,hbA⟩ := mem_sdiff.mp hb
    have aI : a ∉ I := fun hh => haB (mem_inter.mp (hI hh)).2
    have bI : b ∉ I := fun hh => hbA (mem_inter.mp (hI hh)).1
    have neab : a ≠ b := fun e => hbA (e ▸ haA)
    have ha4 : (insert a I).card = 4 := by rw [card_insert_of_notMem aI,hi3]
    have hb4 : (insert b I).card = 4 := by rw [card_insert_of_notMem bI,hi3]
    have af := full A hAF hA5 (insert a I)
      (insert_subset_iff.mpr ⟨haA,hI.trans inter_subset_left⟩) ha4
    have bf := full B hBF hB5 (insert b I)
      (insert_subset_iff.mpr ⟨hbB,hI.trans inter_subset_right⟩) hb4
    let R := insert a I ∪ insert b I
    have hR : R ∈ F := hu _ af _ bf
    have hRe : R = insert a (insert b I) := by ext x; simp [R,or_left_comm]
    have hR5 : R.card = 5 := by
      rw [hRe,card_insert_of_notMem (by simp [aI,neab]),hb4]
    have hm : R ∈ Fs := mem_filter.mpr ⟨hR,hR5⟩
    rw [hFs,mem_insert,mem_singleton] at hm
    rcases hm with eq | eq
    · exact hbA (eq ▸ mem_union_right _ (mem_insert_self _ _))
    · exact haB (eq ▸ mem_union_left _ (mem_insert_self _ _))
  have hI2 : (A ∩ B).card = 2 := by omega
  let L := A \ B
  let R := B \ A
  let I := A ∩ B
  have hcL := card_sdiff_add_card_inter A B
  have hcR := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hcR
  have hL3 : L.card = 3 := by change (A \ B).card = 3; omega
  have hR3 : R.card = 3 := by change (B \ A).card = 3; omega
  have hL2 : (L.powersetCard 2).card = 3 := by rw [card_powersetCard,hL3]; decide
  have hR2 : (R.powersetCard 2).card = 3 := by rw [card_powersetCard,hR3]; decide
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := one_lt_card.mp (show 1 < (L.powersetCard 2).card by omega)
  obtain ⟨T,hT⟩ := card_pos.mp (show 0 < (R.powersetCard 2).card by omega)
  obtain ⟨hTR,hT2⟩ := mem_powersetCard.mp hT
  have qB : I ∪ T ∈ F := by
    apply full B hBF hB5
    · exact union_subset inter_subset_right (hTR.trans sdiff_subset)
    · have hd : Disjoint I T := disjoint_left.mpr (fun i hi ht => (mem_sdiff.mp (hTR ht)).2 (mem_inter.mp hi).1)
      rw [card_union_of_disjoint hd,hI2,hT2]
  let out (X : Finset V) := (I ∪ X) ∪ (I ∪ T)
  have mkSix (X : Finset V) (hx : X ∈ L.powersetCard 2) : out X ∈ F ∧ (out X).card = 6 := by
    obtain ⟨hXL,hX2⟩ := mem_powersetCard.mp hx
    have dIX : Disjoint I X := disjoint_left.mpr (fun i hi hx => (mem_sdiff.mp (hXL hx)).2 (mem_inter.mp hi).2)
    have qA : I ∪ X ∈ F := by
      apply full A hAF hA5
      · exact union_subset inter_subset_left (hXL.trans sdiff_subset)
      · rw [card_union_of_disjoint dIX,hI2,hX2]
    refine ⟨hu _ qA _ qB,?_⟩
    have he : out X = (I ∪ X) ∪ T := by ext i; simp [out,or_left_comm]
    have hdis : Disjoint (I ∪ X) T := by
      apply disjoint_left.mpr
      intro i hi hT
      exact (mem_sdiff.mp (hTR hT)).2
        ((mem_union.mp hi).elim (fun h => (mem_inter.mp h).1) (fun h => (mem_sdiff.mp (hXL h)).1))
    rw [he,card_union_of_disjoint hdis,card_union_of_disjoint dIX,hI2,hX2,hT2]
  have recover (X : Finset V) (hX : X ∈ L.powersetCard 2) : out X ∩ L = X := by
    have hXL := (mem_powersetCard.mp hX).1
    ext i
    constructor
    · intro hi
      obtain ⟨hh,hL⟩ := mem_inter.mp hi
      have hl := (mem_sdiff.mp hL).2
      rcases mem_union.mp hh with hh | hh
      · rcases mem_union.mp hh with hh | hh
        · exact (hl (mem_inter.mp hh).2).elim
        · exact hh
      · rcases mem_union.mp hh with hh | hh
        · exact (hl (mem_inter.mp hh).2).elim
        · exact (hl (mem_sdiff.mp (hTR hh)).1).elim
    · intro hi
      exact mem_inter.mpr ⟨mem_union_left _ (mem_union_right _ hi),hXL hi⟩
  have pS := mkSix P hP
  have qS := mkSix Q hQ
  have eq : out P = out Q := card_le_one.mp h6 _
    (mem_filter.mpr pS) _ (mem_filter.mpr qS)
  have he := congrArg (fun X => X ∩ L) eq
  exact hPQ ((recover _ hP).symm.trans (he.trans (recover _ hQ)))

#print axioms eight_two_fives_some_incomplete
end UnionClosedBoundary
