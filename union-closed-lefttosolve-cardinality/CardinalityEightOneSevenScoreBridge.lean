import CardinalityEightOneSevenCaps
import CardinalityEightOneSevenNumericScore

namespace UnionClosedBoundary.EightOneSeven
open Finset

private theorem inv_bits : ∀ a : Fin 256, bits (bitset a.val) = a.val := by decide +kernel
private theorem enc_union (A B : Finset (Fin 8)) : bits (A ∪ B) = bits A ||| bits B := by
  have h := inv_bits ⟨_,Nat.or_lt_two_pow (n := 8) (bits_lt A) (bits_lt B)⟩
  simpa only [bitset_union,bitset_bits] using h

private theorem enc_contrib (x : Fin 8) (A : Finset (Fin 8)) :
    contribution x A = bitContribution x (bits A) := by
  have h : x ∈ A ↔ (bits A).testBit x.val = true := by
    have h' : x ∈ bitset (bits A) ↔ (bits A).testBit x.val = true := by simp [bitset]
    simpa only [bitset_bits] using h' 
  unfold contribution bitContribution
  rw [rank_bits]
  split
  · rename_i hx
    simp [h.mp hx]
  · rename_i hx
    simp [show ¬ (bits A).testBit x.val = true from fun h' => hx (h.mpr h')]

/-- The exact score check on the remaining normalized two-six-set cases. -/
theorem canonical_two_sixes_positive_score (F : Finset (Finset (Fin 8))) (E : Finset (Fin 8))
    (htop : univ ∈ F) (hC : bitset 127 ∈ F)
    (hD : bitset 159 ∈ F) (hE : E ∈ F) (he : E.card = 6) (hne : E ≠ bitset 159)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h6 : ∀ A ∈ F, A.card = 6 → A = bitset 159 ∨ A = E)
    (h7 : ∀ A ∈ F, A.card = 7 → A = bitset 127)
    (ht : 13 ≤ (F.filter (fun A => A.card = 3)).card)
    (ht' : (F.filter (fun A => A.card = 3)).card ≤ 14) :
    ∃ x : Fin 8, 0 ≤ score F x := by
  classical
  let e := bits E
  let emb : Finset (Fin 8) ↪ ℕ := ⟨bits,bits_injective⟩
  let M := F.map emb
  have h159 : bits (bitset 159) = 159 := by decide +kernel
  have h127 : bits (bitset 127) = 127 := by decide +kernel
  have h255 : bits (univ : Finset (Fin 8)) = 255 := by decide +kernel
  have hD6 : (bitset 159).card = 6 := by decide +kernel
  have hn : e ≠ 159 := by
    intro h
    exact hne (bits_injective (h.trans h159.symm))
  have w : (bitset 159 ∪ E).card ≤ 8 := by simpa using card_le_univ (bitset 159 ∪ E)
  have wt : 6 < (bitset 159 ∪ E).card := by
    by_contra! h
    exact hne ((eq_of_subset_of_card_le subset_union_right (by omega :
      (bitset 159 ∪ E).card ≤ E.card)).trans
      (eq_of_subset_of_card_le subset_union_left (by omega :
      (bitset 159 ∪ E).card ≤ (bitset 159).card)).symm)
  have hg : highGood 159 e = true := by
    unfold highGood
    rw [← h159,← enc_union]
    by_cases h : (bitset 159 ∪ E).card = 7
    · rw [h7 _ (hu _ hD _ hE) h,h127]
      rfl
    · rw [show bitset 159 ∪ E = univ from eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ,Fintype.card_fin]; omega),h255]
      rfl
  have hem : e ∈ highBoard := List.mem_filter.mpr
    ⟨List.mem_range.mpr (bits_lt E),by simp [e,rank_bits,he,show bits E ≠ 159 from hn,show highGood 159 (bits E) = true from hg]⟩
  have hhigh : highSets e ⊆ M := by
    intro a ha
    simp only [highSets,mem_insert,mem_singleton] at ha
    obtain rfl|rfl|rfl|rfl := ha
    · exact mem_map.mpr ⟨_,hD,h159⟩
    · exact mem_map.mpr ⟨_,hE,rfl⟩
    · exact mem_map.mpr ⟨_,hC,h127⟩
    · exact mem_map.mpr ⟨_,htop,h255⟩
  have cnt (r : ℕ) :
      (M.filter (fun a => width a = r)).card = (F.filter (fun A => A.card = r)).card := by
    have eq : M.filter (fun a => width a = r) = (F.filter (fun A => A.card = r)).map emb := by
      ext a
      constructor
      · intro ha
        obtain ⟨ha,hw⟩ := mem_filter.mp ha
        obtain ⟨A,hA,rfl⟩ := mem_map.mp ha
        change width (bits A) = r at hw
        rw [rank_bits] at hw
        exact mem_map.mpr ⟨_,mem_filter.mpr ⟨hA,hw⟩,rfl⟩
      · intro ha
        obtain ⟨A,hA,rfl⟩ := mem_map.mp ha
        obtain ⟨hA,hw⟩ := mem_filter.mp hA
        exact mem_filter.mpr ⟨mem_map.mpr ⟨_,hA,rfl⟩,(rank_bits A).trans hw⟩
    rw [eq,card_map]
  obtain ⟨x,hx⟩ := numeric_score_two_sixes M e hem hhigh
    (fun a ha => by obtain ⟨A,_,rfl⟩ := mem_map.mp ha; exact bits_lt A)
    (fun a ha b hb => by
      obtain ⟨A,hA,rfl⟩ := mem_map.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_map.mp hb
      change bits A ||| bits B ∈ M
      rw [← enc_union]
      exact mem_map.mpr ⟨_,hu A hA B hB,rfl⟩)
    (fun a ha h => by
      obtain ⟨A,hA,rfl⟩ := mem_map.mp ha
      change width (bits A) = 6 at h
      rw [rank_bits] at h
      rcases h6 A hA h with rfl|rfl
      · exact Or.inl h159
      · exact Or.inr rfl)
    (fun a ha h => by
      obtain ⟨A,hA,rfl⟩ := mem_map.mp ha
      change width (bits A) = 7 at h
      rw [rank_bits] at h
      exact (congrArg bits (h7 A hA h)).trans h127)
    (fun a ha => by
      obtain ⟨A,hA,rfl⟩ := mem_map.mp ha
      by_cases hempty : A.Nonempty
      · exact Or.inr ((rank_bits A).symm ▸ hmin A hA hempty)
      · rw [not_nonempty_iff_eq_empty.mp hempty]
        left
        change bits ∅ = 0
        simp [bits])
    (by rwa [cnt]) (by rwa [cnt])
  refine ⟨x,?_⟩
  dsimp only [M] at hx
  rw [sum_map] at hx
  change 0 ≤ ∑ A ∈ F, bitContribution x (bits A) at hx
  simpa only [score,enc_contrib] using hx

#print axioms canonical_two_sixes_positive_score
end UnionClosedBoundary.EightOneSeven
