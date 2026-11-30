import CardinalityEightOneSevenBoard

namespace UnionClosedBoundary.NineMask
open Finset

def bitset (a : ℕ) : Finset (Fin 9) := univ.filter fun i => a.testBit i.val
def bits (A : Finset (Fin 9)) : ℕ := ∑ i ∈ A, 2^i.val
def width (a : ℕ) : ℕ := (0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*a)) % 16


private def oldPart (A : Finset (Fin 9)) : Finset (Fin 8) :=
  univ.filter (fun i => i.castSucc ∈ A)

private theorem bits_decomp (A : Finset (Fin 9)) :
    bits A = 2^8 * (if Fin.last 8 ∈ A then 1 else 0) + EightOneSeven.bits (oldPart A) := by
  classical
  let B := (oldPart A).map Fin.castSuccEmb
  have bun (x : Fin 9) : x ∈ B ↔ x ∈ A ∧ x ≠ Fin.last 8 := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      refine ⟨(mem_filter.mp hi).2,?_⟩
      intro e
      have h := congrArg Fin.val e
      have r := i.isLt
      change i.val = 8 at h
      omega
    · rintro ⟨hx,hne⟩
      have h : x.val < 8 := by
        by_contra! hn
        have e : x.val = 8 := by have := x.isLt; omega
        exact hne (Fin.ext e)
      let i : Fin 8 := ⟨x.val,h⟩
      have he : i.castSucc = x := Fin.ext rfl
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he ▸ hx⟩,he⟩
  have old : bits B = EightOneSeven.bits (oldPart A) := by
    unfold B bits EightOneSeven.bits
    rw [sum_map]
    rfl
  by_cases ha : Fin.last 8 ∈ A
  · have eq : A = insert (Fin.last 8) B := by
      ext x
      rw [mem_insert,bun]
      constructor
      · intro hA
        by_cases h : x = Fin.last 8
        · exact Or.inl h
        · exact Or.inr ⟨hA,h⟩
      · rintro (rfl|h)
        · exact ha
        · exact h.1
    rw [if_pos ha,mul_one]
    calc
      bits A = bits (insert (Fin.last 8) B) := congrArg bits eq
      _ = 2^8 + EightOneSeven.bits (oldPart A) := by
        unfold bits
        rw [sum_insert (fun h => (bun _).mp h |>.2 rfl)]
        exact congrArg ((2^8 : ℕ)+·) old
  · have eq : A = B := by
      ext x
      rw [bun]
      exact ⟨fun h => ⟨h,fun e => ha (e ▸ h)⟩,fun h => h.1⟩
    rw [if_neg ha,mul_zero,zero_add]
    exact (congrArg bits eq).trans old

theorem bits_lt (A : Finset (Fin 9)) : bits A < 512 := by
  rw [bits_decomp]
  have h := EightOneSeven.bits_lt (oldPart A)
  split <;> norm_num <;> omega

theorem bitset_bits (A : Finset (Fin 9)) : bitset (bits A) = A := by
  ext x
  simp only [bitset,mem_filter,mem_univ,true_and]
  rw [bits_decomp,Nat.testBit_two_pow_mul_add (i := 8) _
    (show EightOneSeven.bits (oldPart A) < 2^8 from EightOneSeven.bits_lt _) x.val]
  by_cases hx : x.val < 8
  · rw [if_pos hx]
    let i : Fin 8 := ⟨x.val,hx⟩
    have e : i.castSucc = x := Fin.ext rfl
    change (EightOneSeven.bits (oldPart A)).testBit i.val = true ↔ x ∈ A
    calc
      _ ↔ i ∈ EightOneSeven.bitset (EightOneSeven.bits (oldPart A)) := by
        simp [EightOneSeven.bitset]
      _ ↔ x ∈ A := by
        rw [EightOneSeven.bitset_bits]
        simp [oldPart,e]
  · have eq : x = Fin.last 8 := by
      apply Fin.ext
      change x.val = 8
      have hl := x.isLt
      omega
    subst x
    rw [if_neg hx]
    change ((if Fin.last 8 ∈ A then 1 else 0) : ℕ).testBit 0 = true ↔ _
    by_cases h : Fin.last 8 ∈ A
    · rw [if_pos h]
      exact ⟨fun _ => h,fun _ => by decide⟩
    · rw [if_neg h]
      have h0 : (0 : ℕ).testBit 0 ≠ true := by decide
      exact ⟨fun e => False.elim (h0 e),fun e => False.elim (h e)⟩

theorem bits_injective : Function.Injective bits := by
  intro A B h
  simpa [bitset_bits] using congrArg bitset h

theorem bitset_union (a b : ℕ) : bitset (a ||| b) = bitset a ∪ bitset b := by
  ext i
  simp [bitset,Nat.testBit_or]

theorem invBits : ∀ a : Fin 512, bits (bitset a.val) = a.val := by
  intro a
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 9
  · let b : Fin 9 := ⟨i,h⟩
    apply Bool.eq_iff_iff.mpr
    change (bits (bitset a.val)).testBit b.val = true ↔ a.val.testBit b.val = true
    calc
      _ ↔ b ∈ bitset (bits (bitset a.val)) := ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,
        fun h => (mem_filter.mp h).2⟩
      _ ↔ b ∈ bitset a.val := by rw [bitset_bits]
      _ ↔ _ := ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  · have p : (2:ℕ)^9 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((bits_lt _).trans_le p),
      Nat.testBit_lt_two_pow (a.isLt.trans_le p)]

theorem bits_union (A B : Finset (Fin 9)) : bits (A ∪ B) = bits A ||| bits B := by
  have h := invBits ⟨_,Nat.or_lt_two_pow (n := 9) (bits_lt A) (bits_lt B)⟩
  simpa only [bitset_union,bitset_bits] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block0 : ∀ a ∈ List.range 32, 0 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block1 : ∀ a ∈ List.range 64, 32 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block2 : ∀ a ∈ List.range 96, 64 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block3 : ∀ a ∈ List.range 128, 96 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block4 : ∀ a ∈ List.range 160, 128 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block5 : ∀ a ∈ List.range 192, 160 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block6 : ∀ a ∈ List.range 224, 192 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block7 : ∀ a ∈ List.range 256, 224 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block8 : ∀ a ∈ List.range 288, 256 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block9 : ∀ a ∈ List.range 320, 288 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block10 : ∀ a ∈ List.range 352, 320 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block11 : ∀ a ∈ List.range 384, 352 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block12 : ∀ a ∈ List.range 416, 384 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block13 : ∀ a ∈ List.range 448, 416 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block14 : ∀ a ∈ List.range 480, 448 ≤ a →
    width a = (bitset a).card := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem width_block15 : ∀ a ∈ List.range 512, 480 ≤ a →
    width a = (bitset a).card := by decide +kernel
theorem width_agrees (a : Fin 512) : width a.val = (bitset a.val).card := by
  by_cases h0 : a.val < 32
  · exact width_block0 a.val (List.mem_range.mpr h0) (by omega)
  by_cases h1 : a.val < 64
  · exact width_block1 a.val (List.mem_range.mpr h1) (by omega)
  by_cases h2 : a.val < 96
  · exact width_block2 a.val (List.mem_range.mpr h2) (by omega)
  by_cases h3 : a.val < 128
  · exact width_block3 a.val (List.mem_range.mpr h3) (by omega)
  by_cases h4 : a.val < 160
  · exact width_block4 a.val (List.mem_range.mpr h4) (by omega)
  by_cases h5 : a.val < 192
  · exact width_block5 a.val (List.mem_range.mpr h5) (by omega)
  by_cases h6 : a.val < 224
  · exact width_block6 a.val (List.mem_range.mpr h6) (by omega)
  by_cases h7 : a.val < 256
  · exact width_block7 a.val (List.mem_range.mpr h7) (by omega)
  by_cases h8 : a.val < 288
  · exact width_block8 a.val (List.mem_range.mpr h8) (by omega)
  by_cases h9 : a.val < 320
  · exact width_block9 a.val (List.mem_range.mpr h9) (by omega)
  by_cases h10 : a.val < 352
  · exact width_block10 a.val (List.mem_range.mpr h10) (by omega)
  by_cases h11 : a.val < 384
  · exact width_block11 a.val (List.mem_range.mpr h11) (by omega)
  by_cases h12 : a.val < 416
  · exact width_block12 a.val (List.mem_range.mpr h12) (by omega)
  by_cases h13 : a.val < 448
  · exact width_block13 a.val (List.mem_range.mpr h13) (by omega)
  by_cases h14 : a.val < 480
  · exact width_block14 a.val (List.mem_range.mpr h14) (by omega)
  exact width_block15 a.val (List.mem_range.mpr a.isLt) (by omega)

theorem rank_bits (A : Finset (Fin 9)) : width (bits A) = A.card := by
  rw [show width (bits A) = (bitset (bits A)).card from width_agrees ⟨_,bits_lt A⟩,bitset_bits]

theorem widthTop (a : ℕ) (ha : a < 512) (h9 : width a = 9) : a = 511 := by
  have e : bitset a = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [← width_agrees ⟨a,ha⟩,h9,card_univ]; rfl)
  have i := invBits ⟨a,ha⟩
  rw [e] at i
  have h : bits (univ : Finset (Fin 9)) = 511 := by decide +kernel
  exact i.symm.trans h

theorem widthZero (a : ℕ) (ha : a < 512) (h0 : width a = 0) : a = 0 := by
  have e : bitset a = ∅ := card_eq_zero.mp ((width_agrees ⟨a,ha⟩).symm.trans h0)
  have i := invBits ⟨a,ha⟩
  rw [e] at i
  exact i.symm.trans (by simp [bits])

#print axioms bits_union
end UnionClosedBoundary.NineMask
