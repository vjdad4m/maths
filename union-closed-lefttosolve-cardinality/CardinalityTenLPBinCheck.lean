import CardinalityFiniteLPBin
import CardinalityTenLPDense
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

def rowSparseTerms {n : ℕ} (w : ℤ) : ShapeLPRow n → List (ℕ×ℤ)
  | .unit a => [(a,w)]
  | .union a b => [(a,w),(b,w),(a ||| b,-w)]
  | .score _ => []
  | .known a => [(a,-w)]
  | .fixed a v => [(a,if v then -w else w)]

def sparseCombo {n : ℕ} (L : ShapeLPCombo n) : List (ℕ×ℤ) :=
  L.flatMap (fun v => rowSparseTerms v.1 v.2)

private theorem lpTerm_as_indicator (a u : ℕ) (w : ℤ) :
    lpTerm a (u,w) = w * indicator u a := by
  by_cases h : u=a <;> simp [lpTerm,indicator,h]

theorem lpCombo_sparse_dense {n : ℕ} (L : ShapeLPCombo n) (a : ℕ) :
    lpComboCoeff L a =
      ((sparseCombo L).map (lpTerm a)).sum
      + (2 * (rank n a : ℤ) + 1) * lpMemberWeight (L.filterMap lpScoreRow) a
      - ((rank n a : ℤ) + 1) * lpWeightSum (L.filterMap lpScoreRow) := by
  induction L with
  | nil => simp [sparseCombo, lpComboCoeff, lpMemberWeight, lpWeightSum]
  | cons p L ih =>
    rcases p with ⟨w,r⟩
    change (w:ℤ) * lpRowCoeff r a + lpComboCoeff L a = _
    rw [ih]
    rw [show sparseCombo ((w,r)::L) = rowSparseTerms w r ++ sparseCombo L from by simp [sparseCombo],
      List.map_append,List.sum_append,List.filterMap_cons]
    cases r with
    | unit u =>
      simp [rowSparseTerms,lpTerm_as_indicator,lpRowCoeff,lpScoreRow]; ring
    | known u =>
      simp [rowSparseTerms,lpTerm_as_indicator,lpRowCoeff,lpScoreRow]; ring
    | union u v =>
      simp [rowSparseTerms,lpTerm_as_indicator,lpRowCoeff,lpScoreRow]; ring
    | fixed u b =>
      cases b <;> simp [rowSparseTerms,lpTerm_as_indicator,lpRowCoeff,lpScoreRow] <;> ring
    | score i =>
      cases e : a.testBit i.val <;>
        simp [rowSparseTerms,lpRowCoeff,lpScoreRow,lpMemberWeight,lpWeightSum,
          singletonMaskScore,e] <;> ring

def binaryCheckerLower (mask : ℕ) (L : ShapeLPCombo 10) : ℤ :=
  let t := LPBin.build 10 (sparseCombo L)
  let T := L.filterMap lpScoreRow
  let all := lpWeightSum T
  ∑ a ∈ range 1024, if mask.testBit a then
    let r := rank10Quick a
    min 0 (t.get 10 a + (2*(r:ℤ)+1)*lpMemberWeight T a - ((r:ℤ)+1)*all)
  else 0

theorem binaryCheckerLower_eq (s : OmissionShape) (mask : ℕ) (L : ShapeLPCombo 10)
    (h : LPSlotsChecked s mask) :
    binaryCheckerLower mask L = lpNetLower s L := by
  unfold binaryCheckerLower lpNetLower
  rw [sum_filter]
  rw [show (2:ℕ)^10=1024 by decide]
  apply sum_congr rfl
  intro a ha
  have b := mem_range.mp ha
  rw [show mask.testBit a = shapeLPSlot 10 s a from h ⟨a,b⟩]
  congr 1
  rw [LPBin.get_build _ _ _ b, rank10Quick_eq _ b, lpCombo_sparse_dense L]

theorem lpPass_from_binaryChecker (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo 10) (mask : ℕ) (h : LPSlotsChecked s mask)
    (legal : L.all (fun p => lpRowLegal H S p.2)=true)
    (gap : lpComboRhs L < binaryCheckerLower mask L) :
    lpPass s H S L :=
  ⟨legal,(binaryCheckerLower_eq s mask L h) ▸ gap⟩

#print axioms lpPass_from_binaryChecker
end UnionClosedBoundary.FiniteMask
