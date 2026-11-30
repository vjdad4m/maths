import CardinalityTenStrongChunks
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def strongBaseTerm {n : ℕ} (p : ℕ × StrongLPRow n) : Option (ℕ × ShapeLPRow n) :=
  match p.2 with
  | .base r => some (p.1,r)
  | _ => none

theorem strongComboCoeff_decomp {n : ℕ} (L : StrongLPCombo n) (a : ℕ) :
    strongComboCoeff L a =
      lpComboCoeff (L.filterMap strongBaseTerm) a +
      strongComboCoeff (L.filter (fun p => (strongBaseTerm p).isNone)) a := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨w,r⟩
    cases r <;>
      simp only [strongComboCoeff, lpComboCoeff, strongBaseTerm, strongCoeff, List.map_cons,
        List.sum_cons, List.filterMap_cons, List.filter_cons,
        Option.isNone, Bool.false_eq_true, if_false, if_true] at *
    · rw [ih]
      ring
    · rw [ih]
      ring

def strongFastCachedChunk (mask : ℕ) (L : StrongLPCombo 10) (i : ℕ) : ℤ :=
  let baseRows := L.filterMap strongBaseTerm
  let T := baseRows.filterMap lpScoreRow
  let total := lpWeightSum T
  let localRows := baseRows.filter (lpKeepLocal i)
  let localClique := (L.filter (fun p => (strongBaseTerm p).isNone)).filter
    (fun p => strongRowTouches i p.2)
  ∑ j ∈ range 16,
    let a := 16*i+j
    let r := rank10Quick a
    if mask.testBit a then
      min 0 (lpComboCoeff localRows a + (2*(r:ℤ)+1)*lpMemberWeight T a -
        ((r:ℤ)+1)*total + strongComboCoeff localClique a)
    else 0

theorem strongFastCachedChunk_eq (m : ℕ) (L : StrongLPCombo 10) (i : ℕ) (hi : i < 64) :
    strongFastCachedChunk m L i = strongCachedChunk m L i := by
  unfold strongFastCachedChunk strongCachedChunk
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  have d : (16*i+j)/16=i := by omega
  dsimp only
  rw [rank10Quick_eq _ (by omega), strongCoeff_touched_filter (L.filter (fun p => (strongBaseTerm p).isNone)) d,
    strongCoeff_touched_filter L d, strongComboCoeff_decomp L,
    lpComboCoeff_factor_scores (L.filterMap strongBaseTerm) d]

theorem strongPass_from_fast_cached_chunks (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : StrongLPCombo 10) (m : ℕ) (hm : LPSlotsChecked s m) (d : ℕ → ℤ)
    (legal : ∀ r∈L, strongLegal H S r.2)
    (all : ∀ i : Fin 64, strongFastCachedChunk m L i.val = d i.val)
    (positive : strongComboRhs L < ∑ i ∈ range 64, d i) :
    strongPass s H S L := by
  refine strongPass_from_cached_chunks s H S L m hm d legal ?_ positive
  intro i
  rw [←strongFastCachedChunk_eq m L i.val i.isLt]
  exact all i

#print axioms strongPass_from_fast_cached_chunks
end UnionClosedBoundary.FiniteMask
