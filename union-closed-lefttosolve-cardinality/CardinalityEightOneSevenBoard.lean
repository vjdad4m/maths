import CardinalitySmallClique
import Mathlib.Data.Fintype.EquivFin

namespace UnionClosedBoundary.EightOneSeven
open Finset

def bitset (a : ℕ) : Finset (Fin 8) := univ.filter fun i => a.testBit i.val
def bits (A : Finset (Fin 8)) : ℕ := ∑ i ∈ A, 2^i.val
def width (a : ℕ) : ℕ := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*a)) % 16

theorem width_agrees : ∀ a : Fin 256, width a.val = (bitset a.val).card := by decide +kernel
theorem bitset_bits (A : Finset (Fin 8)) : bitset (bits A) = A := by
  have h : ∀ A ∈ (univ : Finset (Fin 8)).powerset, bitset (bits A) = A := by decide +kernel
  exact h A (mem_powerset.mpr (subset_univ _))
theorem bits_lt (A : Finset (Fin 8)) : bits A < 256 := by
  have h : ∀ A ∈ (univ : Finset (Fin 8)).powerset, bits A < 256 := by decide +kernel
  exact h A (mem_powerset.mpr (subset_univ _))
theorem bits_injective : Function.Injective bits := by
  intro A B h
  simpa [bitset_bits] using congrArg bitset h
theorem bitset_union (a b : ℕ) : bitset (a ||| b) = bitset a ∪ bitset b := by
  ext i
  simp [bitset,Nat.testBit_or]
private theorem bits_univ : bits (univ : Finset (Fin 8)) = 255 := by decide +kernel

theorem rank_bits (A : Finset (Fin 8)) : width (bits A) = A.card := by
  rw [show width (bits A) = (bitset (bits A)).card from width_agrees ⟨_,bits_lt A⟩,bitset_bits]

def highGood (a b : ℕ) : Bool :=
  let w := a ||| b
  w == 127 || w == 255

def highBoard : List ℕ := (List.range 256).filter fun a =>
  width a == 6 && a != 159 && highGood 159 a

def canMeet (S : Finset ℕ) (a b : ℕ) : Bool :=
  let w := a ||| b
  decide (width w ≤ 5 ∨ w ∈ insert 159 S ∨ w = 127 ∨ w = 255)

def lowBoard (S : Finset ℕ) (r : ℕ) : List ℕ :=
  (List.range 256).filter fun a => width a == r &&
    canMeet S a 159 && ((highBoard.filter (· ∈ S)).all (canMeet S a))

def validProfile (S : Finset ℕ) : Bool :=
  (highBoard.filter (· ∈ S)).all fun a =>
    (highBoard.filter (· ∈ S)).all fun b =>
      a == b || highGood a b

def goodBounds (S : Finset ℕ) (t q : ℕ) : Bool :=
  !validProfile S || (!searchClique (canMeet S) 256 (t+1) (lowBoard S 3) &&
    !searchClique (canMeet S) 256 (q+1) (lowBoard S 4))

def profiles (r : ℕ) := highBoard.toFinset.powersetCard r

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem highCap : searchClique highGood highBoard.length 6 highBoard = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem caps1 : ∀ S ∈ profiles 1, goodBounds S 14 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem caps2 : ∀ S ∈ profiles 2, goodBounds S 11 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem caps3 : ∀ S ∈ profiles 3, goodBounds S 11 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem caps4 : ∀ S ∈ profiles 4, goodBounds S 11 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem caps5 : ∀ S ∈ profiles 5, goodBounds S 15 15 = true := by decide +kernel

#print axioms caps5
end UnionClosedBoundary.EightOneSeven
