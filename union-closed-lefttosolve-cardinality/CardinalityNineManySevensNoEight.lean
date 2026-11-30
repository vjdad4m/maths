import CardinalityNineManySevensNoEightBoard
import CardinalityNineNoSevenEight

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

private theorem nine_labels_on_board
    (F : Finset (Finset V)) (U : Finset V) (K : Finset (Finset V)) (k : ℕ)
    (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hn8 : ∀ A ∈ F, A.card ≠ 8) (hK : K.card = k) (hk : k ≤ 4)
    (hKF : ∀ A ∈ K, A ∈ F ∧ A.card = 7) :
    ∃ enc : Finset V → ℕ,
      (∀ A ∈ F, enc A < 512) ∧
      (∀ A ∈ F, width (enc A) = A.card) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ x : ℕ, x ∈ sevens k ↔ x ∈ K.image enc) ∧
      (∀ A ∈ F, enc A ∈ rankBoard k A.card) := by
  classical
  obtain ⟨enc,lim,rank,join,inj,himg⟩ := encode_nine_choose_sevens F U K k hU hsub hu hn8 hK hk hKF
  have memK (x : ℕ) : x ∈ sevens k ↔ x ∈ K.image enc := by
    rw [himg]
    simp [sevens,List.mem_map,mem_image]
  refine ⟨enc,lim,rank,join,inj,memK,?_⟩
  intro A hA
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (lim _ hA),?_⟩
  simp only [rank _ hA,beq_self_eq_true,Bool.true_and]
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨B,hB,rfl⟩ := mem_image.mp ((memK _).mp hb)
  obtain ⟨hBF,hB7⟩ := hKF _ hB
  have hF := hu _ hA _ hBF
  have hcard := card_le_card (hsub _ hF)
  rw [hU] at hcard
  have lo := card_le_card (subset_union_right : B ⊆ A ∪ B)
  rcases (show (A ∪ B).card = 7 ∨ (A ∪ B).card = 9 by have := hn8 _ hF; omega) with h|h
  · have eq : A ∪ B = B := (eq_of_subset_of_card_le subset_union_right (by omega : (A ∪ B).card ≤ B.card)).symm
    simp [← join,eq]
  · have e := widthTop _ (lim _ hF) ((rank _ hF).trans h)
    simp [← join,e]

/-- Three or more sevens and no octics on nine points. The disjoint twin
pairs leave small lower-rank boards and, for zero or one sextic, joint
closure trims the remaining triples. -/
theorem cardinalityWeighted_nine_no_eight_many_sevens
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hn8 : ∀ A ∈ F, A.card ≠ 8)
    (hE : 3 ≤ (F.filter (fun A => A.card = 7)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let E := F.filter (fun A => A.card = 7)
  let S := F.filter (fun A => A.card = 6)
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  change 3 ≤ E.card at hE
  by_cases h4 : 4 ≤ E.card
  · obtain ⟨K,hKE,hK⟩ := exists_subset_card_eq h4
    obtain ⟨f,_,_,_,inj,_,on⟩ := nine_labels_on_board F U K 4 hU hsub hu hn8 hK (by decide)
      (fun _ ha => mem_filter.mp (hKE ha))
    have cnt (r : ℕ) : (F.filter (fun A => A.card = r)).card ≤ (rankBoard 4 r).length := by
      let A := F.filter (fun A => A.card = r)
      have eq : (A.image f).card = A.card := card_image_of_injOn
        (fun B hb C hc he => inj _ (hsub _ (mem_filter.mp hb).1) _ (hsub _ (mem_filter.mp hc).1) he)
      rw [← eq]
      apply (card_le_card ?_).trans (List.toFinset_card_le _)
      intro a ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
      have pn := on B (mem_filter.mp hB).1
      rw [(mem_filter.mp hB).2] at pn
      exact List.mem_toFinset.mpr pn
    have a : T.card ≤ 4 := (cnt 3).trans four_sevens_count.1
    have b : Q.card ≤ 6 := (cnt 4).trans four_sevens_count.2
    apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
    change 15*T.card+9*Q.card ≤ 80+_+15*S.card+33*E.card+_
    omega
  have h3 : E.card = 3 := by omega
  obtain ⟨f,lim,rank,join,inj,k7,on⟩ := nine_labels_on_board F U E 3 hU hsub hu hn8 h3
    (by decide) (fun _ ga => mem_filter.mp ga)
  let TM := T.image f
  let QM := Q.image f
  have tc : TM.card = T.card := card_image_of_injOn
    (fun A ha B hb eq => inj _ (hsub _ (mem_filter.mp ha).1) _ (hsub _ (mem_filter.mp hb).1) eq)
  have qc : QM.card = Q.card := card_image_of_injOn
    (fun A ha B hb eq => inj _ (hsub _ (mem_filter.mp ha).1) _ (hsub _ (mem_filter.mp hb).1) eq)
  have base (r : ℕ) (a : ℕ) (ha : a ∈ (F.filter (fun A => A.card = r)).image f) :
      a ∈ rankBoard 3 r := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    have pp := on A (mem_filter.mp hA).1
    rwa [(mem_filter.mp hA).2] at pp
  have boundOfList (A : Finset ℕ) (L : List ℕ) (h : ∀ a ∈ A, a ∈ L) :
      A.card ≤ L.length :=
    (card_le_card (show A ⊆ L.toFinset from fun a ha => List.mem_toFinset.mpr (h a ha))).trans
      (List.toFinset_card_le _)
  have propSmall (H : List ℕ)
      (hH : ∀ A ∈ F, A.card = 6 → f A ∈ H)
      (a : ℕ) (ha : a ∈ TM) (b : ℕ) (hb : b ∈ TM) :
      joinGood 3 H a b = true := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    have hF := hu _ (mem_filter.mp hA).1 _ (mem_filter.mp hB).1
    have cb := card_union_le A B
    have ha3 := (mem_filter.mp hA).2
    have hb3 := (mem_filter.mp hB).2
    unfold joinGood
    rw [← join]
    by_cases hx : (A ∪ B).card ≤ 5
    · simp [rank _ hF,hx]
    have e6 : (A ∪ B).card = 6 := by omega
    simp [hH _ hF e6]
  by_cases hs0 : S.card = 0
  · have p : T.card ≤ 4 := by
      by_contra! ht
      have no (A : Finset V) (hA : A ∈ F) (h6 : A.card = 6) : f A ∈ ([] : List ℕ) := by
        have am : A ∈ S := mem_filter.mpr ⟨hA,h6⟩
        rw [card_eq_zero.mp hs0] at am
        exact False.elim (notMem_empty _ am)
      have htrue := searchPairedClique_complete (joinGood 3 []) 64 5 (rankBoard 3 3)
        three_sevens_rank_counts.1 TM (base 3) (by rw [tc]; omega) (fun a ha b hb _ => propSmall _ no a ha b hb)
      rw [noSixThreeSevens] at htrue
      contradiction
    have q : Q.card ≤ 12 := qc ▸ ((boundOfList QM _ (base 4)).trans three_sevens_rank_counts.2)
    apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
    change 15*T.card+9*Q.card ≤ 80+_+15*S.card+33*E.card+_
    omega
  obtain ⟨D,hD⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨hDF,hd6⟩ := mem_filter.mp hD
  let d := f D
  have bd : d ∈ rankBoard 3 6 := by have h := on D hDF; rwa [hd6] at h
  have caps := three_sevens_sextic_board d bd
  have atD (A : Finset V) (hA : A ∈ F) : sixGood 3 d (f A) = true := by
    have hF := hu _ hA _ hDF
    have lo := card_le_card (subset_union_right : D ⊆ A ∪ D)
    have hi := card_le_card (hsub _ hF)
    rw [hU] at hi
    unfold sixGood
    change (f A ||| f D == f D || f A ||| f D == 511 || (sevens 3).contains (f A ||| f D)) = true
    rw [← join]
    rcases (show (A ∪ D).card = 6 ∨ (A ∪ D).card = 7 ∨ (A ∪ D).card = 9 by
      have := hn8 _ hF; omega) with h|h|h
    · have eq : A ∪ D = D := (eq_of_subset_of_card_le subset_union_right (by omega : (A ∪ D).card ≤ D.card)).symm
      simp [eq]
    · have m : f (A ∪ D) ∈ sevens 3 := (k7 _).mpr (mem_image_of_mem _ (mem_filter.mpr ⟨hF,h⟩))
      simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem]
      exact Or.inr m
    · have e := widthTop _ (lim _ hF) ((rank _ hF).trans h)
      simp [e]
  have refined (r : ℕ) (a : ℕ) (ha : a ∈ (F.filter (fun A => A.card = r)).image f) :
      a ∈ rankBoardAtSix 3 d r := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    exact List.mem_filter.mpr ⟨base _ _ (mem_image_of_mem _ hA),atD A (mem_filter.mp hA).1⟩
  have q : Q.card ≤ 9 := qc ▸ ((boundOfList QM _ (refined 4)).trans caps.2.1)
  by_cases hs1 : S.card = 1
  · have one : S = {D} := by
      obtain ⟨B,hB⟩ := card_eq_one.mp hs1
      have e : D = B := mem_singleton.mp (hB ▸ hD)
      rw [e]; exact hB
    have hT7 : T.card ≤ 7 := by
      by_contra! ht
      have yes (A : Finset V) (hA : A ∈ F) (h6 : A.card = 6) : f A ∈ [d] := by
        have m : A ∈ S := mem_filter.mpr ⟨hA,h6⟩
        rw [one,mem_singleton] at m
        simp [m,d]
      have htrue := searchPairedClique_complete (joinGood 3 [d]) 64 8 (rankBoardAtSix 3 d 3)
        (caps.1.trans (by decide)) TM (refined 3) (by rw [tc]; omega)
        (fun a ha b hb _ => propSmall _ yes a ha b hb)
      exact Bool.noConfusion (caps.2.2.symm.trans htrue)
    apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
    change 15*T.card+9*Q.card ≤ 80+_+15*S.card+33*E.card+_
    omega
  have t : T.card ≤ 8 := tc ▸ ((boundOfList TM _ (refined 3)).trans caps.1)
  apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
  change 15*T.card+9*Q.card ≤ 80+_+15*S.card+33*E.card+_
  omega

#print axioms cardinalityWeighted_nine_no_eight_many_sevens
end UnionClosedBoundary
