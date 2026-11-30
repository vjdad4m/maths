import CardinalityTenLPSparse
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.unusedSimpArgs false

def pop4 (a : ℕ) : ℕ := ([0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4] : List ℕ)[a]!
def rank10Quick (a : ℕ) : ℕ := pop4 (a % 16) + pop4 (a / 16 % 16) + pop4 (a / 256)

private theorem rank10Quick_table : ∀ a : Fin 1024, rank10Quick a.val = rank 10 a.val :=
  by decide +kernel

theorem rank10Quick_eq (a : ℕ) (ha : a < 1024) : rank10Quick a = rank 10 a :=
  rank10Quick_table ⟨a,ha⟩

def lpScoreRow {n : ℕ} (p : ℕ × ShapeLPRow n) : Option (ℕ × Fin n) :=
  match p.2 with
  | .score i => some (p.1,i)
  | _ => none

def lpKeepLocal {n : ℕ} (b : ℕ) (p : ℕ × ShapeLPRow n) : Bool :=
  (lpScoreRow p).isNone && lpRowTouches b p.2

def lpWeightSum {n : ℕ} (T : List (ℕ × Fin n)) : ℤ :=
  (T.map fun p => (p.1:ℤ)).sum

def lpMemberWeight {n : ℕ} (T : List (ℕ × Fin n)) (a : ℕ) : ℤ :=
  (T.map fun p => if a.testBit p.2.val then (p.1:ℤ) else 0).sum

theorem lpComboCoeff_factor_scores {n b a : ℕ} (L : ShapeLPCombo n) (hb : a / 16 = b) :
    lpComboCoeff L a =
      lpComboCoeff (L.filter (lpKeepLocal b)) a
      + (2 * (rank n a : ℤ) + 1) * lpMemberWeight (L.filterMap lpScoreRow) a
      - ((rank n a : ℤ) + 1) * lpWeightSum (L.filterMap lpScoreRow) := by
  induction L with
  | nil => simp [lpComboCoeff, lpMemberWeight, lpWeightSum]
  | cons p L ih =>
    rcases p with ⟨w,r⟩
    cases r with
    | score i =>
      change (w:ℤ) * singletonMaskScore i a + lpComboCoeff L a = _
      rw [ih]
      cases ht : a.testBit i.val <;>
        simp [List.filter_cons, List.filterMap_cons, lpKeepLocal, lpScoreRow, lpMemberWeight, lpWeightSum,
          lpComboCoeff, singletonMaskScore, ht] <;> ring
    | unit u | known u | fixed u v =>
      by_cases h : u/16 = b
      · simp [List.filter_cons, List.filterMap_cons, lpKeepLocal, lpScoreRow, lpRowTouches, h, lpComboCoeff] at *
        rw [ih]
        ring
      · have z : ¬u=a := fun e => h ((congrArg (fun t : ℕ => t/16) e).trans hb)
        simp [List.filter_cons, List.filterMap_cons, lpKeepLocal, lpScoreRow, lpRowTouches, h, lpComboCoeff,
          lpRowCoeff, indicator, z] at *
        exact ih
    | union u v =>
      cases h : lpRowTouches b (.union (n := n) u v)
      · have z := lpRowCoeff_eq_zero_of_not_touches (.union (n := n) u v) hb h
        simpa [List.filter_cons, List.filterMap_cons, lpKeepLocal, lpScoreRow, h, lpComboCoeff, z] using ih
      · simp [List.filter_cons, List.filterMap_cons, lpKeepLocal, lpScoreRow, h, lpComboCoeff] at *
        rw [ih]
        ring

def lpDenseChunkValue (s : OmissionShape) (L : ShapeLPCombo 10) (i : ℕ) : ℤ :=
  let T := L.filterMap lpScoreRow
  let total := lpWeightSum T
  let localRows := L.filter (lpKeepLocal i)
  ∑ j ∈ range 16,
    let a := 16*i+j
    let r := rank10Quick a
    if a == 0 || (decide (3≤r) && allowsShape 10 s a) then
      min 0 (lpComboCoeff localRows a + (2*(r:ℤ)+1)*lpMemberWeight T a - ((r:ℤ)+1)*total)
    else 0

theorem lpDenseChunkValue_eq (s : OmissionShape) (L : ShapeLPCombo 10) (i : ℕ)
    (hi : i < 64) : lpDenseChunkValue s L i = lpChunkValue s L i := by
  unfold lpDenseChunkValue lpChunkValue shapeLPSlot
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  dsimp only
  rw [rank10Quick_eq _ (by omega), lpComboCoeff_factor_scores L (b := i) (a := 16*i+j) (by omega)]

theorem lpPass_from_dense_chunks (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo 10) (d : ℕ → ℤ)
    (legal : L.all (fun r => lpRowLegal H S r.2)=true)
    (all : ∀ i : Fin 64, lpDenseChunkValue s L i.val = d i.val)
    (positive : lpComboRhs L < ∑ i ∈ range 64, d i) :
    lpPass s H S L := by
  refine lpPass_from_chunks s H S L d legal ?_ positive
  intro i
  rw [← lpDenseChunkValue_eq _ _ _ i.isLt]
  exact all i

/-- The immutable slot mask is checked once for all certificates with the same shape. -/
abbrev LPSlotsChecked (s : OmissionShape) (m : ℕ) : Prop :=
  ∀ a : Fin 1024, m.testBit a.val = shapeLPSlot 10 s a.val

def lpCachedChunkValue (mask : ℕ) (L : ShapeLPCombo 10) (i : ℕ) : ℤ :=
  let T := L.filterMap lpScoreRow
  let total := lpWeightSum T
  let localRows := L.filter (lpKeepLocal i)
  ∑ j ∈ range 16,
    let a := 16*i+j
    let r := rank10Quick a
    if mask.testBit a then
      min 0 (lpComboCoeff localRows a + (2*(r:ℤ)+1)*lpMemberWeight T a - ((r:ℤ)+1)*total)
    else 0

theorem lpCachedChunkValue_eq (s : OmissionShape) (m : ℕ) (hm : LPSlotsChecked s m)
    (L : ShapeLPCombo 10) (i : ℕ) (hi : i < 64) :
    lpCachedChunkValue m L i = lpDenseChunkValue s L i := by
  unfold lpCachedChunkValue lpDenseChunkValue
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  have b : 16*i+j < 1024 := by omega
  dsimp only
  rw [show m.testBit (16*i+j) = shapeLPSlot 10 s (16*i+j) from hm ⟨_,b⟩]
  rw [rank10Quick_eq _ b]
  rfl

theorem lpPass_from_cached_chunks (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo 10) (m : ℕ) (hm : LPSlotsChecked s m) (d : ℕ → ℤ)
    (legal : L.all (fun r => lpRowLegal H S r.2)=true)
    (all : ∀ i : Fin 64, lpCachedChunkValue m L i.val = d i.val)
    (positive : lpComboRhs L < ∑ i ∈ range 64, d i) :
    lpPass s H S L := by
  refine lpPass_from_dense_chunks s H S L d legal ?_ positive
  intro i
  rw [← lpCachedChunkValue_eq s m hm L _ i.isLt]
  exact all i

#print axioms lpPass_from_cached_chunks
#print axioms lpPass_from_dense_chunks
end UnionClosedBoundary.FiniteMask
