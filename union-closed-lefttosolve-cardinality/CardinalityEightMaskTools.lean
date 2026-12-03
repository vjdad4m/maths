import CardinalitySmallClique
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.Colex

namespace UnionClosedBoundary.EightOneSeven
open Finset

def bitset (a : ℕ) : Finset (Fin 8) := univ.filter fun i => a.testBit i.val
def bits (A : Finset (Fin 8)) : ℕ := ∑ i ∈ A, 2^i.val
def width (a : ℕ) : ℕ := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*a)) % 16

theorem width_agrees : ∀ a : Fin 256, width a.val = (bitset a.val).card := by decide +kernel
theorem bitset_bits (A : Finset (Fin 8)) : bitset (bits A) = A := by
  let e : Fin 8 ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have h : (bits A).bitIndices.toFinset = A.map e := by
    rw [← Finset.toFinset_bitIndices_sum_two_pow (A.map e),sum_map]
    rfl
  ext i
  simp only [bitset,mem_filter,mem_univ,true_and]
  rw [←Nat.mem_bitIndices,←List.mem_toFinset,h]
  simp [e]
private theorem bits_univ : bits (univ : Finset (Fin 8)) = 255 := by decide +kernel

theorem bits_lt (A : Finset (Fin 8)) : bits A < 256 := by
  have h : bits A ≤ bits (univ : Finset (Fin 8)) := by
    unfold bits
    exact sum_le_sum_of_subset (subset_univ _)
  rw [bits_univ] at h
  omega
theorem bits_injective : Function.Injective bits := by
  intro A B h
  simpa [bitset_bits] using congrArg bitset h
theorem bitset_union (a b : ℕ) : bitset (a ||| b) = bitset a ∪ bitset b := by
  ext i
  simp [bitset,Nat.testBit_or]
theorem rank_bits (A : Finset (Fin 8)) : width (bits A) = A.card := by
  rw [show width (bits A) = (bitset (bits A)).card from width_agrees ⟨_,bits_lt A⟩,bitset_bits]

end UnionClosedBoundary.EightOneSeven
