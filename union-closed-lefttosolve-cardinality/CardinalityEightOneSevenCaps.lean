import CardinalityEightOneSevenBoard

namespace UnionClosedBoundary.EightOneSeven
open Finset

private theorem bits_bitset : ∀ a : Fin 256, bits (bitset a.val) = a.val := by decide +kernel
private theorem noOverflow {a b : ℕ} (ha : a < 256) (hb : b < 256) : a ||| b < 256 :=
  Nat.or_lt_two_pow (n := 8) ha hb
private theorem bits_union (A B : Finset (Fin 8)) : bits (A ∪ B) = bits A ||| bits B := by
  have h := bits_bitset ⟨_,noOverflow (bits_lt A) (bits_lt B)⟩
  simpa only [bitset_union,bitset_bits] using h
private theorem bits_top : bits (univ : Finset (Fin 8)) = 255 := by decide +kernel
private theorem rankD : (bitset 159).card = 6 := by decide +kernel

private theorem caps_from_check (S : Finset ℕ) (r cap : ℕ)
    (h : searchClique (canMeet S) 256 (cap+1) (lowBoard S r) = false)
    (F : Finset (Finset (Fin 8)))
    (hmem : ∀ A ∈ F, A.card = r → bits A ∈ lowBoard S r)
    (hgood : ∀ A ∈ F, ∀ B ∈ F, canMeet S (bits A) (bits B) = true) :
    (F.filter (fun A => A.card = r)).card ≤ cap := by
  let C := F.filter (fun A => A.card = r)
  let R := C.map ⟨bits,bits_injective⟩
  have hcard : R.card = C.card := card_map _
  have hlen : (lowBoard S r).length ≤ 256 := by
    unfold lowBoard
    exact (List.length_filter_le ..).trans_eq List.length_range
  change C.card ≤ cap
  by_contra hn
  have hh := searchClique_complete (canMeet S) 256 (cap+1) (lowBoard S r) hlen R
      (fun a ha => by
        obtain ⟨A,hA,hEq⟩ := mem_map.mp ha
        obtain ⟨hAF,hAr⟩ := mem_filter.mp hA
        exact hEq ▸ hmem A hAF hAr)
      (by omega) (fun a ha b hb _ => by
        obtain ⟨A,hA,hEqA⟩ := mem_map.mp ha
        obtain ⟨B,hB,hEqB⟩ := mem_map.mp hb
        exact hEqA ▸ hEqB ▸ hgood A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
  rw [h] at hh
  contradiction

/-- Rank caps for the normalized unique-seven case with at least two six-sets.
The six-set through the omitted point is `159`; all other six-sets
are enumerated by their admissible union pattern. -/
theorem canonical_unique_seven_caps (F : Finset (Finset (Fin 8)))
    (hD : bitset 159 ∈ F)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h7 : ∀ A ∈ F, A.card = 7 → A = bitset 127)
    (hl : 2 ≤ (F.filter (fun A => A.card = 6)).card) :
    let s := (F.filter (fun A => A.card = 6)).card
    let t := (F.filter (fun A => A.card = 3)).card
    let q := (F.filter (fun A => A.card = 4)).card
    (s = 2 ∧ t ≤ 14 ∧ q ≤ 11) ∨ (s = 3 ∧ t ≤ 11 ∧ q ≤ 8) ∨
    (s = 4 ∧ t ≤ 11 ∧ q ≤ 10) ∨ (s = 5 ∧ t ≤ 11 ∧ q ≤ 11) ∨
    (s = 6 ∧ t ≤ 15 ∧ q ≤ 15) := by
  classical
  let H := F.filter (fun A => A.card = 6)
  change 2 ≤ H.card at hl
  let sh := H.map ⟨bits,bits_injective⟩
  let S := sh.erase 159
  have hD' : (159 : ℕ) ∈ sh := by
    apply mem_map.mpr
    exact ⟨bitset 159,mem_filter.mpr ⟨hD,rankD⟩,by decide +kernel⟩
  have hsc : S.card + 1 = H.card := by
    have h1 : 0 < sh.card := card_pos.mpr ⟨159,hD'⟩
    have h2 : sh.card = H.card := card_map _
    dsimp only [S]
    rw [card_erase_of_mem hD']
    omega
  have data (a : ℕ) (ha : a ∈ S) : ∃ A ∈ F, A.card = 6 ∧ bits A = a := by
    obtain ⟨A,hA,hEq⟩ := mem_map.mp (mem_erase.mp ha).2
    exact ⟨A,(mem_filter.mp hA).1,(mem_filter.mp hA).2,hEq⟩
  have high (A : Finset (Fin 8)) (hAF : A ∈ F) (hA6 : A.card = 6)
      (B : Finset (Fin 8)) (hBF : B ∈ F) (hB6 : B.card = 6) (hn : A ≠ B) :
      highGood (bits A) (bits B) = true := by
    have le : (A ∪ B).card ≤ 8 := by simpa using card_le_univ (A ∪ B)
    have gt : 6 < (A ∪ B).card := by
      by_contra! h
      exact hn ((eq_of_subset_of_card_le subset_union_left (by omega : (A ∪ B).card ≤ A.card)).trans
        (eq_of_subset_of_card_le subset_union_right (by omega : (A ∪ B).card ≤ B.card)).symm)
    unfold highGood
    rw [← bits_union]
    by_cases h : (A ∪ B).card = 7
    · rw [h7 _ (hu A hAF B hBF) h]
      decide +kernel
    · have e : A ∪ B = univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ,Fintype.card_fin]; omega)
      rw [e,bits_top]
      rfl
  have hS (a : ℕ) (ha : a ∈ S) : a ∈ highBoard := by
    obtain ⟨A,hAF,hA6,hEq⟩ := data a ha
    have h159 : bits (bitset 159) = 159 := by decide +kernel
    have hn : a ≠ 159 := (mem_erase.mp ha).1
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (hEq ▸ bits_lt A),?_⟩
    have hg := high (bitset 159) hD rankD A hAF hA6 (fun h => hn (by rw [← hEq,← h159,h]))
    rw [h159,hEq] at hg
    have hw : width a = 6 := by rw [← hEq,rank_bits,hA6]
    simp [hw,hn,hg]
  have hPair (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (hn : a ≠ b) :
      highGood a b = true := by
    obtain ⟨A,hAF,hA6,rfl⟩ := data a ha
    obtain ⟨B,hBF,hB6,rfl⟩ := data b hb
    exact high A hAF hA6 B hBF hB6 (fun h => hn (congrArg bits h))
  have hv : validProfile S = true := by
    unfold validProfile
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    by_cases h : a = b
    · simp [h]
    · apply Bool.or_eq_true_iff.mpr
      exact Or.inr (hPair a (decide_eq_true_eq.mp (List.mem_filter.mp ha).2)
        b (decide_eq_true_eq.mp (List.mem_filter.mp hb).2) h)
  have hlarge : H.card ≤ 6 := by
    by_contra! hn
    have hh := searchClique_complete highGood highBoard.length 6 highBoard le_rfl S
      hS (by omega) hPair
    rw [highCap] at hh
    contradiction
  have low (A : Finset (Fin 8)) (hA : A ∈ F) (B : Finset (Fin 8)) (hB : B ∈ F) :
      canMeet S (bits A) (bits B) = true := by
    unfold canMeet
    rw [← bits_union,decide_eq_true_eq,rank_bits]
    have le : (A ∪ B).card ≤ 8 := by simpa using card_le_univ (A ∪ B)
    by_cases h5 : (A ∪ B).card ≤ 5
    · exact Or.inl h5
    by_cases h6 : (A ∪ B).card = 6
    · right; left
      have hr : bits (A ∪ B) ∈ sh := mem_map.mpr ⟨_,mem_filter.mpr ⟨hu A hA B hB,h6⟩,rfl⟩
      rwa [insert_erase hD']
    by_cases h77 : (A ∪ B).card = 7
    · exact Or.inr (Or.inr (Or.inl (by rw [h7 _ (hu A hA B hB) h77]; decide +kernel)))
    · have top : A ∪ B = univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ,Fintype.card_fin]; omega)
      exact Or.inr (Or.inr (Or.inr (by rw [top,bits_top])))
  have hlb (r : ℕ) (A : Finset (Fin 8)) (hA : A ∈ F) (hAr : A.card = r) :
      bits A ∈ lowBoard S r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (bits_lt A),?_⟩
    have hh := low A hA (bitset 159) hD
    rw [show bits (bitset 159) = 159 by decide +kernel] at hh
    simp only [rank_bits,hAr,beq_self_eq_true,hh,Bool.true_and]
    apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨B,hBF,_,rfl⟩ := data b (decide_eq_true_eq.mp (List.mem_filter.mp hb).2)
    exact low A hA B hBF
  have compute {s t q : ℕ} (hs : S.card = s)
      (hh : ∀ X ∈ profiles s, goodBounds X t q = true) :
      (F.filter (fun A => A.card = 3)).card ≤ t ∧ (F.filter (fun A => A.card = 4)).card ≤ q := by
    have cc := hh S (mem_powersetCard.mpr ⟨fun a ha => List.mem_toFinset.mpr (hS a ha),hs⟩)
    simp only [goodBounds,hv,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true'] at cc
    exact ⟨caps_from_check S 3 t cc.1 F (hlb 3) low,caps_from_check S 4 q cc.2 F (hlb 4) low⟩
  change (H.card = 2 ∧ _) ∨ _
  rcases (show H.card = 2 ∨ H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 by omega) with h|h|h|h|h
  · exact Or.inl ⟨h,compute (by omega) caps1⟩
  · exact Or.inr (Or.inl ⟨h,compute (by omega) caps2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h,compute (by omega) caps3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,compute (by omega) caps4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,compute (by omega) caps5⟩)))

#print axioms canonical_unique_seven_caps
end UnionClosedBoundary.EightOneSeven
