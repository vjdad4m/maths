import DagSevenFastSwap

open DagPathSquare
namespace DagSeven
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 2600000

theorem fast_swap_4_bit_0 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 0=m.testBit 0 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 0=m.testBit 0
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_1 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 1=m.testBit 1 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 1=m.testBit 1
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_3 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 3=m.testBit 3 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 3=m.testBit 3
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_6 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 6=m.testBit 10 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 6=m.testBit 10
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_10 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 10=m.testBit 6 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 10=m.testBit 6
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_15 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 15=m.testBit 15 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 15=m.testBit 15
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_2 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 2=m.testBit 2 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 2=m.testBit 2
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_4 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 4=m.testBit 4 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 4=m.testBit 4
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_7 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 7=m.testBit 11 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 7=m.testBit 11
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_11 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 11=m.testBit 7 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 11=m.testBit 7
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_16 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 16=m.testBit 16 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 16=m.testBit 16
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_5 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 5=m.testBit 5 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 5=m.testBit 5
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_8 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 8=m.testBit 12 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 8=m.testBit 12
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_12 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 12=m.testBit 8 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 12=m.testBit 8
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_17 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 17=m.testBit 17 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 17=m.testBit 17
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_9 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 9=m.testBit 13 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 9=m.testBit 13
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_13 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 13=m.testBit 9 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 13=m.testBit 9
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_18 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 18=m.testBit 18 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 18=m.testBit 18
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_14 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 14=m.testBit 14 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 14=m.testBit 14
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_19 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 19=m.testBit 20 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 19=m.testBit 20
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

theorem fast_swap_4_bit_20 (m : ℕ) :
    ((fastSwapNat m 4) % 2^21).testBit 20=m.testBit 19 := by
  change (((m &&& 507967) ||| ((m &&& 960) <<< 4) ||| ((m &&& 15360) >>> 4) ||| ((m &&& 524288) <<< 1) ||| ((m &&& 1048576) >>> 1)) % 2^21).testBit 20=m.testBit 19
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  norm_num [Nat.testBit_eq_decide_div_mod_eq]

end DagSeven
