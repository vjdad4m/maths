import CardinalityNinePartitionMarks
import Mathlib.Order.Interval.Finset.Nat

namespace UnionClosedBoundary
open Finset NineMask

def nineInterval (l n : ℕ) : Finset (Fin 9) :=
  univ.filter fun x => l ≤ x.val ∧ x.val < l+n

theorem card_nineInterval (l n : ℕ) (cap : l+n ≤ 9) : (nineInterval l n).card = n := by
  have a : (nineInterval l n).map Fin.valEmbedding = Ico l (l+n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_Ico.mpr (mem_filter.mp hy).2
    · intro hx
      obtain ⟨lo,hi⟩ := mem_Ico.mp hx
      let y : Fin 9 := ⟨x,hi.trans_le cap⟩
      exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,lo,hi⟩,rfl⟩
  rw [← card_map Fin.valEmbedding,a,Nat.card_Ico]
  omega

def blockPrefix (d : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range i, d j

theorem blockPrefix_succ (d : ℕ → ℕ) (i : ℕ) :
    blockPrefix d (i+1) = blockPrefix d i + d i := sum_range_succ d i

theorem blockPrefix_mono (d : ℕ → ℕ) : Monotone (blockPrefix d) := by
  intro i j h
  exact sum_le_sum_of_subset (range_mono h)

variable {V : Type*} [DecidableEq V]

/-- Pack disjoint blocks consecutively into nine slots, in any prescribed order. -/
theorem encode_nine_interval_blocks
    (U : Finset V) (hU : U.card = 9) {k : ℕ}
    (A : Fin k → Finset V) (d : ℕ → ℕ)
    (asub : ∀ i, A i ⊆ U)
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (dsz : ∀ i : Fin k, d i.val = (A i).card) :
    blockPrefix d k ≤ 9 ∧ ∃ f : Finset V → ℕ,
      (∀ P, f P < 512) ∧ (∀ P ⊆ U, width (f P) = P.card) ∧
      (∀ x < 512, ∃ P ⊆ U, f P = x) ∧
      (∀ P Q, f (P ∪ Q) = f P ||| f Q) ∧
      (∀ P ⊆ U, ∀ Q ⊆ U, f P = f Q → P = Q) ∧
      (∀ P Q, f (P ∩ Q) = f P &&& f Q) ∧
      (∀ i : Fin k, f (A i) = bits (nineInterval (blockPrefix d i.val) (d i.val))) := by
  classical
  have cut : (univ.biUnion A).card ≤ 9 :=
    (card_le_card (Finset.biUnion_subset.mpr fun i _ => asub i)).trans_eq hU
  have e := card_biUnion (s := (univ : Finset (Fin k))) (t := A)
    (fun i _ j _ hij => dis i j hij)
  have sum : (∑ j ∈ range k, d j) = ∑ i : Fin k, (A i).card := by
    refine sum_bij (fun j hj => (⟨j,mem_range.mp hj⟩ : Fin k))
      (fun _ _ => mem_univ _) (fun a _ b _ h => congrArg Fin.val h) ?_ ?_
    · intro i _
      exact ⟨i.val,mem_range.mpr i.isLt,Fin.ext rfl⟩
    · intro j hj
      exact dsz ⟨j,mem_range.mp hj⟩
  rw [e,← sum] at cut
  let B (i : Fin k) := nineInterval (blockPrefix d i.val) (d i.val)
  have sz (i : Fin k) : (A i).card = (B i).card := by
    rw [dsz i |>.symm]
    apply (card_nineInterval _ _ _).symm
    rw [← blockPrefix_succ]
    exact (blockPrefix_mono d (by have := i.isLt; omega)).trans cut
  have bd (i j : Fin k) (ij : i ≠ j) : Disjoint (B i) (B j) := by
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨l₁,r₁⟩ := (mem_filter.mp hi).2
    obtain ⟨l₂,r₂⟩ := (mem_filter.mp hj).2
    have ne : i.val ≠ j.val := fun h => ij (Fin.ext h)
    rcases (show i.val < j.val ∨ j.val < i.val by omega) with h|h
    · have q := blockPrefix_mono d (Nat.succ_le_of_lt h)
      rw [blockPrefix_succ] at q
      omega
    · have q := blockPrefix_mono d (Nat.succ_le_of_lt h)
      rw [blockPrefix_succ] at q
      omega
  obtain ⟨f,lim,rank,surj,join,inj,inter,enc,_⟩ :=
    encode_nine_mark_blocks U hU A B asub sz dis bd
  exact ⟨cut,f,lim,rank,surj,join,inj,inter,enc⟩

#print axioms encode_nine_interval_blocks
end UnionClosedBoundary
