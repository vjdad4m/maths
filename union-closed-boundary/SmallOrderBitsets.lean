import SmallOrderSpec
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange

namespace UnionClosedBoundary.SmallOrder
open Finset

/-- Decode the low (n) bits into a subset of `Fin n`. -/
def decode (n a : Nat) : Finset (Fin n) :=
  univ.filter fun i => a.testBit i.val

@[simp] theorem mem_decode {n a : Nat} {i : Fin n} :
    i ∈ decode n a ↔ a.testBit i.val = true := by
  simp [decode]

@[simp] theorem decode_zero (n : Nat) : decode n 0 = ∅ := by
  ext i
  simp

theorem decode_and (n a b : Nat) :
    decode n (a &&& b) = decode n a ∩ decode n b := by
  ext i
  simp

theorem decode_injective_bounded {n a b : Nat} (ha : a < 2^n) (hb : b < 2^n)
    (e : decode n a = decode n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · let j : Fin n := ⟨i,hi⟩
    have hh := congrArg (fun s : Finset (Fin n) => j ∈ s) e
    simp only [mem_decode,j] at hh
    cases hx : a.testBit i <;> cases hy : b.testBit i <;> simp_all
  · have hai : a < 2^i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
    have hbi : b < 2^i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hai,Nat.testBit_lt_two_pow hbi]

theorem submask_iff_decode_subset {n a b : Nat} (ha : a < 2^n) :
    submask a b = true ↔ decode n a ⊆ decode n b := by
  simp only [submask,beq_iff_eq]
  constructor
  · intro h
    have he := congrArg (decode n) h
    rw [decode_and] at he
    exact fun i hi => (mem_inter.mp (he.symm ▸ hi)).2
  · intro h
    rw [Nat.and_comm]
    apply decode_injective_bounded (hb := ha) (Nat.and_lt_two_pow _ ha)
    rw [decode_and,inter_comm,inter_eq_left.mpr h]

theorem order_eq_card_decode (n a : Nat) : order n a = (decode n a).card := by
  unfold order decode
  rw [← List.map_coe_finRange n, List.filter_map, List.length_map, Fin.univ_def]
  simp only [Finset.card, Finset.filter, Multiset.filter_coe, Multiset.coe_card]
  congr 1
  apply List.filter_congr
  intro i _
  change a.testBit i.val = decide (a.testBit i.val = true)
  cases a.testBit i.val <;> rfl

theorem decode_bijective (n : Nat) :
    Function.Bijective (fun a : Fin (2^n) => decode n a.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun a b h => Fin.ext (decode_injective_bounded a.isLt b.isLt h),
    by simp [Fintype.card_finset]⟩

/-- Translate an intersection-closed family to the bounded numerical masks.
There is no need for an arbitrary choice of encoding in this direction. -/
def encodeFamily (n : Nat) (C : Finset (Finset (Fin n))) : Finset Nat :=
  (range (2^n)).filter fun a => decode n a ∈ C

theorem encodeFamily_inter (n : Nat) (C : Finset (Finset (Fin n))) (hc : InterClosed C) :
    ∀ a ∈ encodeFamily n C, ∀ b ∈ encodeFamily n C, (a &&& b) ∈ encodeFamily n C := by
  intro a ha b hb
  obtain ⟨_,hA⟩ := mem_filter.mp ha
  obtain ⟨hB,hB'⟩ := mem_filter.mp hb
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.and_lt_two_pow a (mem_range.mp hB)),?_⟩
  rw [decode_and]
  exact hc _ hA _ hB'

theorem eligibleMasks_bounded {n a : Nat} {core : List Nat}
    (ha : a ∈ (eligibleMasks n core).toList) : a < 2^n := by
  simp only [eligibleMasks,List.toList_toArray,List.mem_filter,List.mem_range] at ha
  exact ha.1

/-- Each bounded small member of a family appears among the eligible
masks if the encoded core of every element is a subset of that member. -/
theorem eligible_of_decoded {n a : Nat} {core : List Nat}
    (ha : a < 2^n) (hs : (decode n a).card ≤ 5)
    (hb : ∀ i < n, core[i]?.getD 0 < 2^n)
    (hc : ∀ i : Fin n, i ∈ decode n a → decode n (core[i.val]?.getD 0) ⊆ decode n a) :
    a ∈ (eligibleMasks n core).toList := by
  simp only [eligibleMasks,List.toList_toArray,List.mem_filter,List.mem_range]
  refine ⟨ha,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,order_eq_card_decode]
  refine ⟨hs,List.all_eq_true.mpr ?_⟩
  intro i hi
  have hin := List.mem_range.mp hi
  cases he : used i a with
  | false => simp [he]
  | true =>
    simp only [he,Bool.not_true,Bool.false_or]
    exact (submask_iff_decode_subset (hb i hin)).mpr
      (hc ⟨i,hin⟩ (mem_decode.mpr he))

#print axioms decode_injective_bounded
#print axioms encodeFamily_inter
end UnionClosedBoundary.SmallOrder
