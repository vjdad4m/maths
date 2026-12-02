import EightTwoExitResolutionData

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false
def bitN (w : Word) (i : ℕ) : ℕ := if x w i then 1 else 0
theorem bitN_le (w : Word) (i : ℕ) : bitN w i≤1 := by unfold bitN; split <;> decide

theorem cast_bitN (w : Word) (i : ℕ) : BitVec.ofNat 6 (bitN w i) =
    (if x w i then 1#6 else 0#6) := by unfold bitN; split <;> rfl

theorem bit_fixed (w : Word) (j : Atom) (b : Bool) {C : List (Literal Atom)}
    (h : ¬ CNF.Clause.eval (bitAssign w) C=true) (hj : (j,!b)∈C) :
    x w j.val=b := by
  by_contra hn
  apply h
  refine RupLite.sat_lit.mpr ⟨(j,!b),hj,?_⟩
  simp only [RupLite.hit,bitAssign]
  cases e : x w j.val <;> cases b <;> simp_all

theorem dn0 (w : Word) : BitVec.ofNat 6 (3)=d0 w := by
  simp [BitVec.ofNat_add,cast_bitN,d0]

theorem dN0 (w : Word) : (d0 w).toNat=3 := by
  rw [←dn0 w,BitVec.toNat_ofNat]

theorem dn1 (w : Word) : BitVec.ofNat 6 (1 + bitN w 0 + bitN w 1 + bitN w 2 + bitN w 3)=d1 w := by
  simp [BitVec.ofNat_add,cast_bitN,d1]

theorem dN1 (w : Word) : (d1 w).toNat=1 + bitN w 0 + bitN w 1 + bitN w 2 + bitN w 3 := by
  rw [←dn1 w,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h0 := bitN_le w 0
  have h1 := bitN_le w 1
  have h2 := bitN_le w 2
  have h3 := bitN_le w 3
  omega

theorem dn2 (w : Word) : BitVec.ofNat 6 (1 + bitN w 4 + bitN w 5 + bitN w 6 + bitN w 7)=d2 w := by
  simp [BitVec.ofNat_add,cast_bitN,d2]

theorem dN2 (w : Word) : (d2 w).toNat=1 + bitN w 4 + bitN w 5 + bitN w 6 + bitN w 7 := by
  rw [←dn2 w,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h4 := bitN_le w 4
  have h5 := bitN_le w 5
  have h6 := bitN_le w 6
  have h7 := bitN_le w 7
  omega

theorem dn3 (w : Word) : BitVec.ofNat 6 (1 + bitN w 8 + bitN w 9 + bitN w 10 + bitN w 11)=d3 w := by
  simp [BitVec.ofNat_add,cast_bitN,d3]

theorem dN3 (w : Word) : (d3 w).toNat=1 + bitN w 8 + bitN w 9 + bitN w 10 + bitN w 11 := by
  rw [←dn3 w,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h8 := bitN_le w 8
  have h9 := bitN_le w 9
  have h10 := bitN_le w 10
  have h11 := bitN_le w 11
  omega

theorem dn4 (w : Word) : BitVec.ofNat 6 (0 + bitN w 0 + bitN w 4 + bitN w 8 + bitN w 12 + bitN w 13 + bitN w 14)=d4 w := by
  simp [BitVec.ofNat_add,cast_bitN,d4]

theorem dN4 (w : Word) : (d4 w).toNat=0 + bitN w 0 + bitN w 4 + bitN w 8 + bitN w 12 + bitN w 13 + bitN w 14 := by
  rw [←dn4 w,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h0 := bitN_le w 0
  have h4 := bitN_le w 4
  have h8 := bitN_le w 8
  have h12 := bitN_le w 12
  have h13 := bitN_le w 13
  have h14 := bitN_le w 14
  omega

theorem dn5 (w : Word) : BitVec.ofNat 6 (0 + bitN w 1 + bitN w 5 + bitN w 9 + bitN w 12 + bitN w 15 + bitN w 16)=d5 w := by
  simp [BitVec.ofNat_add,cast_bitN,d5]

theorem dN5 (w : Word) : (d5 w).toNat=0 + bitN w 1 + bitN w 5 + bitN w 9 + bitN w 12 + bitN w 15 + bitN w 16 := by
  rw [←dn5 w,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h1 := bitN_le w 1
  have h5 := bitN_le w 5
  have h9 := bitN_le w 9
  have h12 := bitN_le w 12
  have h15 := bitN_le w 15
  have h16 := bitN_le w 16
  omega

theorem dn6 (w : Word) : BitVec.ofNat 6 (0 + bitN w 2 + bitN w 6 + bitN w 10 + bitN w 13 + bitN w 15 + bitN w 17)=d6 w := by
  simp [BitVec.ofNat_add,cast_bitN,d6]

theorem dN6 (w : Word) : (d6 w).toNat=0 + bitN w 2 + bitN w 6 + bitN w 10 + bitN w 13 + bitN w 15 + bitN w 17 := by
  rw [←dn6 w,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h2 := bitN_le w 2
  have h6 := bitN_le w 6
  have h10 := bitN_le w 10
  have h13 := bitN_le w 13
  have h15 := bitN_le w 15
  have h17 := bitN_le w 17
  omega

theorem dn7 (w : Word) : BitVec.ofNat 6 (0 + bitN w 3 + bitN w 7 + bitN w 11 + bitN w 14 + bitN w 16 + bitN w 17)=d7 w := by
  simp [BitVec.ofNat_add,cast_bitN,d7]

theorem dN7 (w : Word) : (d7 w).toNat=0 + bitN w 3 + bitN w 7 + bitN w 11 + bitN w 14 + bitN w 16 + bitN w 17 := by
  rw [←dn7 w,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h3 := bitN_le w 3
  have h7 := bitN_le w 7
  have h11 := bitN_le w 11
  have h14 := bitN_le w 14
  have h16 := bitN_le w 16
  have h17 := bitN_le w 17
  omega

theorem sumN (w : Word) (S : d0 w + d1 w + d2 w + d3 w + d4 w + d5 w + d6 w + d7 w=22#6) :
    bitN w 0 + bitN w 1 + bitN w 2 + bitN w 3 + bitN w 4 + bitN w 5 + bitN w 6 + bitN w 7 + bitN w 8 + bitN w 9 + bitN w 10 + bitN w 11 + bitN w 12 + bitN w 13 + bitN w 14 + bitN w 15 + bitN w 16 + bitN w 17=8 := by
  rw [←dn0,←dn1,←dn2,←dn3,←dn4,←dn5,←dn6,←dn7] at S
  simp only [←BitVec.ofNat_add] at S
  have E := congrArg BitVec.toNat S
  simp only [BitVec.toNat_ofNat] at E
  have h0 := bitN_le w 0
  have h1 := bitN_le w 1
  have h2 := bitN_le w 2
  have h3 := bitN_le w 3
  have h4 := bitN_le w 4
  have h5 := bitN_le w 5
  have h6 := bitN_le w 6
  have h7 := bitN_le w 7
  have h8 := bitN_le w 8
  have h9 := bitN_le w 9
  have h10 := bitN_le w 10
  have h11 := bitN_le w 11
  have h12 := bitN_le w 12
  have h13 := bitN_le w 13
  have h14 := bitN_le w 14
  have h15 := bitN_le w 15
  have h16 := bitN_le w 16
  have h17 := bitN_le w 17
  omega

end CubicAttachment.EightTwoExit
