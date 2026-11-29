import SmallOrderBitsets
import SmallOrderDirect

namespace UnionClosedBoundary.SmallOrder
open Finset

/-- The direct signed contribution, expressed without any bit operations. -/
def setEntry {n : Nat} (i : Fin n) (A T : Finset (Fin n)) : Int :=
  if i ∈ T ∧ A ⊆ T then (if i ∈ A then -1 else 1) else 0

theorem entry_eq_setEntry {n a t : Nat} (i : Fin n) (ha : a < 2^n) :
    entry i.val a t = setEntry i (decode n a) (decode n t) := by
  unfold entry setEntry used
  simp only [Bool.and_eq_true, submask_iff_decode_subset ha, mem_decode]

theorem windowMasks_nodup (n : Nat) : (windowMasks n).Nodup :=
  (List.nodup_range).filter _

theorem mem_windowMasks {n t : Nat} :
    t ∈ windowMasks n ↔ t < 2^n ∧ (decode n t).card = 5 := by
  simp [windowMasks,order_eq_card_decode]

/-- The bit-mask windows enumerate the five-element subsets exactly once. -/
theorem windowSum_decode {n : Nat} (f : Finset (Fin n) → Int) :
    ((windowMasks n).map fun t => f (decode n t)).sum =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard 5, f T := by
  rw [← List.sum_toFinset _ (windowMasks_nodup n)]
  refine sum_bij (fun t _ => decode n t) ?_ ?_ ?_ ?_
  · intro t ht
    have hh : t ∈ windowMasks n := List.mem_toFinset.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_windowMasks.mp hh).2⟩
  · intro t ht u hu e
    exact decode_injective_bounded
      (mem_windowMasks.mp (List.mem_toFinset.mp ht)).1
      (mem_windowMasks.mp (List.mem_toFinset.mp hu)).1 e
  · intro T hT
    obtain ⟨t,e⟩ := (decode_bijective n).2 T
    refine ⟨t.val,List.mem_toFinset.mpr (mem_windowMasks.mpr ⟨t.isLt,?_⟩),e⟩
    change decode n t.val = T at e
    rw [e]
    exact (mem_powersetCard.mp hT).2
  · intros
    rfl

#print axioms windowSum_decode
end UnionClosedBoundary.SmallOrder
