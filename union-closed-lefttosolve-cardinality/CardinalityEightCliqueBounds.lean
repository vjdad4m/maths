import CardinalitySmallClique
import Mathlib.Data.Fintype.EquivFin

namespace UnionClosedBoundary
open Finset

private def bitset (a : ℕ) : Finset (Fin 8) := univ.filter fun i => a.testBit i.val
private def width (a : ℕ) : ℕ := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*a)) % 16

private theorem width_agrees : ∀ a : Fin 256, width a.val = (bitset a.val).card := by
  decide +kernel
private def bits (A : Finset (Fin 8)) : ℕ := ∑ i ∈ A, 2^i.val

private theorem bitset_bits (A : Finset (Fin 8)) : bitset (bits A) = A := by
  have h : ∀ A ∈ (univ : Finset (Fin 8)).powerset, bitset (bits A) = A := by decide +kernel
  exact h A (mem_powerset.mpr (subset_univ _))

private theorem bits_lt (A : Finset (Fin 8)) : bits A < 256 := by
  have h : ∀ A ∈ (univ : Finset (Fin 8)).powerset, bits A < 256 := by decide +kernel
  exact h A (mem_powerset.mpr (subset_univ _))

private theorem bitset_union (a b : ℕ) : bitset (a ||| b) = bitset a ∪ bitset b := by
  ext i
  simp [bitset,Nat.testBit_or]

private theorem bitset_inj : Function.Injective bits := by
  intro A B h
  simpa only [bitset_bits] using congrArg bitset h

private def quads : List ℕ := (List.range 256).filter fun a => width a == 4
private def sixes : List ℕ := (List.range 256).filter fun a => width a == 6
private def good (s : ℕ) (a b : ℕ) : Bool :=
  let w := a ||| b
  decide (width w ≤ 5 ∨ w = s ∨ w = 127 ∨ w = 191 ∨ w = 255)

private def eligible (s : ℕ) : List ℕ :=
  if s = 0 then quads else quads.filter (good s s)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem zeroSix : searchClique (good 0) 70 8 (eligible 0) = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem oneSix : ∀ s ∈ sixes,
    searchClique (good s) 70 16 (eligible s) = false := by decide +kernel

private theorem len_quads : quads.length = 70 := by decide +kernel

private theorem eligible_len (s : ℕ) : (eligible s).length ≤ 70 := by
  unfold eligible
  split
  · rw [len_quads]
  · exact (List.length_filter_le ..).trans_eq len_quads

private theorem canonical7a : bitset 127 = (univ : Finset (Fin 8)).erase 7 := by decide +kernel
private theorem canonical7b : bitset 191 = (univ : Finset (Fin 8)).erase 6 := by decide +kernel
private theorem canonical8 : bitset 255 = (univ : Finset (Fin 8)) := by decide +kernel

private theorem canon_bits : ∀ a ∈ List.range 256, bits (bitset a) = a := by decide +kernel

private theorem or_lt {a b : ℕ} (ha : a < 256) (hb : b < 256) : a ||| b < 256 := by
  have h := Nat.or_lt_two_pow (n := 8) ha hb
  exact h

private theorem good_iff {s a b : ℕ} (ha : a < 256) (hb : b < 256) (hs : s < 256) :
    good s a b = true ↔
      (bitset a ∪ bitset b).card ≤ 5 ∨ bitset a ∪ bitset b = bitset s ∨
      bitset a ∪ bitset b = (univ : Finset (Fin 8)).erase 7 ∨
      bitset a ∪ bitset b = (univ : Finset (Fin 8)).erase 6 ∨
      bitset a ∪ bitset b = univ := by
  have ew : ∀ n < 256, (a ||| b) = n ↔ bitset (a ||| b) = bitset n := by
    intro n hn
    refine ⟨congrArg bitset,?_⟩
    intro h
    have c := congrArg bits h
    rw [canon_bits _ (List.mem_range.mpr (or_lt ha hb)),canon_bits _ (List.mem_range.mpr hn)] at c
    exact c
  unfold good
  rw [decide_eq_true_eq, ew _ hs, ew _ (by decide : 127 < 256),
    ew _ (by decide : 191 < 256), ew _ (by decide : 255 < 256)]
  rw [width_agrees ⟨_,or_lt ha hb⟩]
  simp only [bitset_union,canonical7a,canonical7b,canonical8]

/-- Exact small-board check: with at most one six-set and with seven-sets
among the two marked omissions, the number of quartics is at most seven
if there is no six-set and at most fifteen otherwise. -/
theorem eight_marked_quartic_bound
    (F : Finset (Finset (Fin 8))) (S : Finset (Fin 8))
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h7 : ∀ A ∈ F, A.card = 7 → A = univ.erase 7 ∨ A = univ.erase 6)
    (h6 : ∀ A ∈ F, A.card = 6 → A = S)
    (hs : S = ∅ ∨ S ∈ F ∧ S.card = 6) :
    (F.filter (fun A => A.card = 4)).card ≤ (if S = ∅ then 7 else 15) := by
  classical
  let s := bits S
  have hS : bitset s = S := bitset_bits S
  have hSlt : s < 256 := bits_lt S
  let Q := F.filter (fun A => A.card = 4)
  let R := Q.map ⟨bits,bitset_inj⟩
  have pairgood (A B : Finset (Fin 8)) (hA : A ∈ F) (hB : B ∈ F) :
      good s (bits A) (bits B) = true := by
    apply (good_iff (bits_lt A) (bits_lt B) hSlt).mpr
    rw [bitset_bits,bitset_bits,hS]
    have h := card_le_univ (A ∪ B)
    rw [Fintype.card_fin] at h
    by_cases hl : (A ∪ B).card ≤ 5
    · exact Or.inl hl
    by_cases hh : (A ∪ B).card = 6
    · exact Or.inr (Or.inl (h6 _ (hu A hA B hB) hh))
    by_cases hh' : (A ∪ B).card = 7
    · rcases h7 _ (hu A hA B hB) hh' with eq|eq
      · exact Or.inr (Or.inr (Or.inl eq))
      · exact Or.inr (Or.inr (Or.inr (Or.inl eq)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin]; omega)))))
  have hR : ∀ b ∈ R, b ∈ eligible s := by
    intro b hb
    obtain ⟨A,hA,he⟩ := mem_map.mp hb
    change bits A = b at he
    rw [← he]
    obtain ⟨hAF,hA4⟩ := mem_filter.mp hA
    have hq : bits A ∈ quads := List.mem_filter.mpr
      ⟨List.mem_range.mpr (bits_lt A),by rw [show width (bits A) = (bitset (bits A)).card from width_agrees ⟨_,bits_lt A⟩,bitset_bits,hA4]; rfl⟩
    unfold eligible
    split
    · exact hq
    · rename_i hne
      refine List.mem_filter.mpr ⟨hq,?_⟩
      rcases hs with eq|⟨hf,_⟩
      · exact False.elim (hne (by simp [s,eq,bits]))
      · exact pairgood S A hf hAF
  have hPair : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → good s a b = true := by
    intro a ha b hb _
    obtain ⟨A,hA,heA⟩ := mem_map.mp ha
    obtain ⟨B,hB,heB⟩ := mem_map.mp hb
    change bits A = a at heA
    change bits B = b at heB
    rw [← heA,← heB]
    exact pairgood A B (mem_filter.mp hA).1 (mem_filter.mp hB).1
  have hQR : R.card = Q.card := card_map _
  change Q.card ≤ _
  rcases hs with he|⟨_,hs6⟩
  · have hsz : s = 0 := by simp [s,he,bits]
    rw [if_pos he]
    by_contra h
    have heval := searchClique_complete (good s) 70 8 (eligible s) (eligible_len s)
      R hR (by omega) hPair
    rw [hsz,zeroSix] at heval
    contradiction
  · have hne : S ≠ ∅ := fun h => by simp [h] at hs6
    have hmem : s ∈ sixes := List.mem_filter.mpr
      ⟨List.mem_range.mpr hSlt,by rw [show width s = (bitset s).card from width_agrees ⟨_,hSlt⟩,hS,hs6]; rfl⟩
    rw [if_neg hne]
    by_contra h
    have heval := searchClique_complete (good s) 70 16 (eligible s) (eligible_len s)
      R hR (by omega) hPair
    rw [oneSix s hmem] at heval
    contradiction

#print axioms eight_marked_quartic_bound
end UnionClosedBoundary
