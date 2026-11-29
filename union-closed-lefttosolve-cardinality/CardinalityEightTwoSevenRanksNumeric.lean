import CardinalityEightTwoSevenRanksBoard

namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven

private theorem width8_eq {a : ℕ} (ha : a < 256) (h : width a = 8) : a = 255 := by
  have hc : ∀ a ∈ List.range 256, width a = 8 → a = 255 := by decide +kernel
  exact hc _ (List.mem_range.mpr ha) h

private theorem widthBound {a : ℕ} (ha : a < 256) : width a ≤ 8 := by
  rw [show width a = (bitset a).card from width_agrees ⟨_,ha⟩]
  simpa using card_le_univ (bitset a)

private theorem invBits : ∀ a : Fin 256, bits (bitset a.val) = a.val := by decide +kernel
private theorem encUnion (A B : Finset (Fin 8)) : bits (A ∪ B) = bits A ||| bits B := by
  have h := invBits ⟨_,Nat.or_lt_two_pow (n := 8) (bits_lt A) (bits_lt B)⟩
  simpa only [bitset_union,bitset_bits] using h

/-- Fourteen of the fifteen quartics on a sextic generate all six quintics. -/
private theorem dense_quartics_force_six_fives (M R : Finset ℕ) (s : ℕ)
    (hs : s < 256) (hs6 : width s = 6)
    (hM : ∀ a ∈ M, a < 256)
    (hu : ∀ a ∈ M, ∀ b ∈ M, a ||| b ∈ M)
    (hR : R ⊆ M) (hR4 : ∀ a ∈ R, width a = 4) (hcard : R.card = 14)
    (hsub : ∀ a ∈ R, a ||| s = s) :
    6 ≤ (M.filter (fun a => width a = 5)).card := by
  classical
  let W := bitset s
  let P := W.powersetCard 5
  let A := R.image bitset
  have hw : W.card = 6 := (width_agrees ⟨s,hs⟩).symm.trans hs6
  have hp : P.card = 6 := by rw [card_powersetCard,hw]; decide
  have ainj : Set.InjOn bitset (↑R : Set ℕ) := by
    intro a ha b hb e
    have ea := invBits ⟨a,hM a (hR ha)⟩
    have eb := invBits ⟨b,hM b (hR hb)⟩
    exact ea.symm.trans ((congrArg bits e).trans eb)
  have ha : A.card = 14 := (card_image_of_injOn ainj).trans hcard
  have hs4 : A ⊆ W.powersetCard 4 := by
    intro X hX
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hX
    have h := congrArg bitset (hsub a ha)
    rw [bitset_union] at h
    exact mem_powersetCard.mpr ⟨by change bitset a ⊆ bitset s; rw [← h]; exact subset_union_left,
      (width_agrees ⟨a,hM a (hR ha)⟩).symm.trans (hR4 a ha)⟩
  have full (X : Finset (Fin 8)) (hX : X ∈ P) : bits X ∈ M.filter (fun a => width a = 5) := by
    obtain ⟨hXW,hX5⟩ := mem_powersetCard.mp hX
    let B := X.powersetCard 4
    have hBW : B ⊆ W.powersetCard 4 := fun Y hY =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp hY).1.trans hXW,(mem_powersetCard.mp hY).2⟩
    have hb5 : B.card = 5 := by rw [card_powersetCard,hX5]; decide
    have hsum := card_union_add_card_inter A B
    have hle := card_le_card (union_subset hs4 hBW)
    rw [card_powersetCard,hw] at hle
    change (A ∪ B).card ≤ 15 at hle
    obtain ⟨Y,hY⟩ := card_pos.mp (by omega : 0 < (A ∩ B).card)
    have hE : 0 < ((A ∩ B).erase Y).card := by rw [card_erase_of_mem hY]; omega
    obtain ⟨Z,hZ⟩ := card_pos.mp hE
    obtain ⟨hZY,hZ⟩ := mem_erase.mp hZ
    obtain ⟨hYA,hYB⟩ := mem_inter.mp hY
    obtain ⟨hZA,hZB⟩ := mem_inter.mp hZ
    obtain ⟨hYX,hY4⟩ := mem_powersetCard.mp hYB
    obtain ⟨hZX,hZ4⟩ := mem_powersetCard.mp hZB
    have hEq : Y ∪ Z = X := eq_of_subset_of_card_le (union_subset hYX hZX) (by
      by_contra! hn
      have eY : Y = Y ∪ Z := eq_of_subset_of_card_le subset_union_left (by omega)
      have eZ : Z = Y ∪ Z := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hZY (eZ.trans eY.symm))
    obtain ⟨y,hy,hey⟩ := mem_image.mp hYA
    obtain ⟨z,hz,hez⟩ := mem_image.mp hZA
    have ey : bits Y = y := hey ▸ invBits ⟨y,hM y (hR hy)⟩
    have ez : bits Z = z := hez ▸ invBits ⟨z,hM z (hR hz)⟩
    refine mem_filter.mpr ⟨?_,(rank_bits X).trans hX5⟩
    rw [← hEq,encUnion,ey,ez]
    exact hu y (hR hy) z (hR hz)
  have hcard := card_le_card_of_injOn bits (s := P) (t := M.filter (fun a => width a = 5))
    full (fun X _ Y _ h => bits_injective h)
  rwa [hp] at hcard

/-- The two-seven rank budgets when at most two six-sets occur. -/
theorem twoSevenMaskBounds (M : Finset ℕ)
    (hlim : ∀ a ∈ M, a < 256)
    (hu : ∀ a ∈ M, ∀ b ∈ M, a ||| b ∈ M)
    (h7 : ∀ a ∈ M, width a = 7 → a = 127 ∨ a = 191) :
    let S := M.filter (fun a => width a = 6)
    let P := M.filter (fun a => width a = 5)
    let Q := M.filter (fun a => width a = 4)
    (S.card = 0 → P.card ≤ 3) ∧ (S.card = 1 → P.card ≤ 5 → Q.card ≤ 13) ∧
    (S.card = 2 → Q.card ≤ 18) := by
  classical
  let S := M.filter (fun a => width a = 6)
  let P := M.filter (fun a => width a = 5)
  let Q := M.filter (fun a => width a = 4)
  have H (a : ℕ) (ha : a ∈ M) : allows S a := by
    have hl := widthBound (hlim a ha)
    by_cases h : width a ≤ 5
    · exact Or.inl h
    by_cases hs : width a = 6
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨ha,hs⟩))
    by_cases he : width a = 7
    · rcases h7 a ha he with e|e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (width8_eq (hlim a ha) (by omega)))))
  have hGood (a : ℕ) (ha : a ∈ M) (b : ℕ) (hb : b ∈ M) : good S a b = true :=
    decide_eq_true_eq.mpr (H _ (hu a ha b hb))
  have B (r a : ℕ) (ha : a ∈ M) (hr : width a = r) : a ∈ board S r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (hlim a ha),?_⟩
    simp only [hr,beq_self_eq_true,Bool.true_and,decide_eq_true_eq]
    exact fun b hb => H _ (hu _ ha _ (mem_filter.mp hb).1)
  have len (r : ℕ) : (board S r).length ≤ 256 := by
    unfold board
    exact (List.length_filter_le ..).trans_eq List.length_range
  have hsm : S ⊆ sixMasks := by
    intro a ha
    obtain ⟨hm,hr⟩ := mem_filter.mp ha
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (hlim a hm),by simp [hr]⟩)
  change (S.card = 0 → P.card ≤ 3) ∧ (S.card = 1 → P.card ≤ 5 → Q.card ≤ 13) ∧
    (S.card = 2 → Q.card ≤ 18)
  refine ⟨?_,?_,?_⟩
  · intro he
    by_contra! hp
    have hc := searchClique_complete (good S) 256 4 (board S 5) (len 5) P
      (fun a ha => B 5 a (mem_filter.mp ha).1 (mem_filter.mp ha).2) (by omega)
      (fun a ha b hb _ => hGood a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
    have e : S = ∅ := card_eq_zero.mp he
    rw [e,v0] at hc
    contradiction
  · intro hs hp
    by_contra! hq
    obtain ⟨s,he⟩ := card_eq_one.mp hs
    have hsM : s ∈ sixMasks := hsm (by rw [he]; exact mem_singleton_self _)
    obtain ⟨R,hR,hR14⟩ := exists_subset_card_eq (show 14 ≤ Q.card by omega)
    have hC : auditCliques (good S) (fun A => decide (∀ a ∈ A, a ||| s = s))
        256 14 (board S 4) ∅ = true := by rw [he]; exact v1 s hsM
    have h := auditCliques_sound (good S) (fun A => decide (∀ a ∈ A, a ||| s = s))
      256 14 (board S 4) ∅ R (len 4)
      (fun a ha => B 4 a (mem_filter.mp (hR ha)).1 (mem_filter.mp (hR ha)).2) hR14
      (fun a ha b hb _ => hGood a (mem_filter.mp (hR ha)).1 b (mem_filter.mp (hR hb)).1) hC
    rw [empty_union] at h
    have hsm' : s ∈ S := by rw [he]; exact mem_singleton_self _
    obtain ⟨hms,hsix⟩ := mem_filter.mp hsm'
    have hic := dense_quartics_force_six_fives M R s (hlim s hms) hsix hlim hu
      (fun a ha => (mem_filter.mp (hR ha)).1) (fun a ha => (mem_filter.mp (hR ha)).2)
      hR14 (decide_eq_true_eq.mp h)
    change 6 ≤ P.card at hic
    omega
  · intro hs
    by_contra! hq
    have hr := v2 S (mem_powersetCard.mpr ⟨hsm,hs⟩)
      (fun a ha b hb => H _ (hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1))
    have h := searchClique_complete (good S) 256 19 (board S 4) (len 4) Q
      (fun a ha => B 4 a (mem_filter.mp ha).1 (mem_filter.mp ha).2) (by omega)
      (fun a ha b hb _ => hGood a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
    rw [hr] at h
    contradiction

#print axioms twoSevenMaskBounds
end UnionClosedBoundary.EightTwoSeven
