import CardinalityFiniteMaskBlocks
import CardinalityNineIntervalPacking
import Mathlib.Order.Interval.Finset.Nat

namespace UnionClosedBoundary
open Finset FiniteMask

def finiteInterval (m l n : ℕ) : Finset (Fin m) :=
  univ.filter fun x => l ≤ x.val ∧ x.val < l+n

theorem card_finiteInterval (m l n : ℕ) (cap : l+n ≤ m) : (finiteInterval m l n).card = n := by
  have a : (finiteInterval m l n).map Fin.valEmbedding = Ico l (l+n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_Ico.mpr (mem_filter.mp hy).2
    · intro hx
      obtain ⟨lo,hi⟩ := mem_Ico.mp hx
      let y : Fin m := ⟨x,hi.trans_le cap⟩
      exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,lo,hi⟩,rfl⟩
  rw [← card_map Fin.valEmbedding,a,Nat.card_Ico]
  omega

variable {V : Type*} [DecidableEq V]

/-- Pack disjoint blocks consecutively into finitely many slots, in any prescribed order. -/
theorem encode_finite_interval_blocks
    {m k : ℕ} (U : Finset V) (hU : U.card = m)
    (A : Fin k → Finset V) (d : ℕ → ℕ)
    (asub : ∀ i, A i ⊆ U)
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (dsz : ∀ i : Fin k, d i.val = (A i).card) :
    blockPrefix d k ≤ m ∧ ∃ f : Finset V → ℕ,
      (∀ P, f P < 2^m) ∧ (∀ P ⊆ U, (decode m (f P)).card = P.card) ∧
      (∀ x < 2^m, ∃ P ⊆ U, f P = x) ∧
      (∀ P Q, f (P ∪ Q) = f P ||| f Q) ∧
      (∀ P ⊆ U, ∀ Q ⊆ U, f P = f Q → P = Q) ∧
      (∀ P Q, f (P ∩ Q) = f P &&& f Q) ∧
      (∀ i : Fin k, f (A i) = code (finiteInterval m (blockPrefix d i.val) (d i.val))) := by
  classical
  have cut : (univ.biUnion A).card ≤ m :=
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
  let B (i : Fin k) := finiteInterval m (blockPrefix d i.val) (d i.val)
  have sz (i : Fin k) : (A i).card = (B i).card := by
    rw [dsz i |>.symm]
    apply (card_finiteInterval _ _ _ _).symm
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
    encode_finite_mask_blocks U hU A B asub sz dis bd
  exact ⟨cut,f,lim,rank,surj,join,inj,inter,enc⟩

theorem finiteInterval_code (n l k : ℕ) (cap : l+k≤n) :
    code (finiteInterval n l k) = full k <<< l := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [code_test,Nat.testBit_shiftLeft]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨lo,hi⟩ := (mem_filter.mp hj).2
    simp [lo,full_test_nat]
    omega
  · intro h
    by_cases hi : l≤i
    · simp [hi,full_test_nat] at h
      let j : Fin n := ⟨i,by omega⟩
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hi,by change i<l+k; omega⟩,rfl⟩
    · simp [hi] at h

#print axioms encode_finite_interval_blocks
#print axioms finiteInterval_code
end UnionClosedBoundary
