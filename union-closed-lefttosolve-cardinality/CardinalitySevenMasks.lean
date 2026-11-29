import CardinalityReplay
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

namespace UnionClosedBoundary.Search.Seven

open Finset
abbrev Mask := Fin 128

/-- The finite search indexes complement sets by membership bit patterns. -/
def maskSet (m : Mask) : Finset (Fin 7) :=
  univ.filter (fun k => m.val.testBit k.val = true)

theorem maskSet_injective : Function.Injective maskSet := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · have eq := congrArg (fun s : Finset (Fin 7) => (⟨i,hi⟩ : Fin 7) ∈ s) h
    have hiff : a.val.testBit i = true ↔ b.val.testBit i = true := by
      simpa [maskSet] using iff_of_eq eq
    cases ha : a.val.testBit i <;> cases hb : b.val.testBit i <;> simp_all
  · have hpow : 128 ≤ 2^i := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)
      exact this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hpow)]

theorem maskSet_bijective : Function.Bijective maskSet := by
  apply (Fintype.bijective_iff_injective_and_card maskSet).2
  exact ⟨maskSet_injective,by simp [Fintype.card_finset]⟩

def maskMeet (a b : Mask) : Mask :=
  Fin.ofNat 128 (a.val &&& b.val)

theorem maskSet_meet (a b : Mask) :
    maskSet (maskMeet a b) = maskSet a ∩ maskSet b := by
  have hh : a.val &&& b.val < 128 := by
    exact lt_of_le_of_lt Nat.and_le_left a.isLt
  ext k
  simp [maskSet,maskMeet,Fin.ofNat,Nat.mod_eq_of_lt hh,Bool.and_eq_true]

#print axioms maskSet_bijective
#print axioms maskSet_meet

end UnionClosedBoundary.Search.Seven
