import CardinalityFiniteLPEKR
import CardinalityFiniteLPStrong
import CardinalityFiniteLPFixedTriple
import CardinalityElevenLPOverlapBonus

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
set_option maxHeartbeats 2400000

/-- The dense verifier extends the clique rows with a certified uniform
intersection bound. The row data supply masks and their codimension,
never a manually asserted bound. -/
inductive DenseLPRow (n : ℕ)
  | core (r : StrongLPRow n)
  | ekr (u r : ℕ) (C : List ℕ)
  | guard (i j k : Fin n)
  | credit (i j k : Fin n)
  | triple (i j k : Fin n)
  | overlap5
  | overlapBonus
  deriving Repr

def overlapRowLegal (H : List ℕ) (S : List (ℕ×Bool)) : Prop :=
  (7∈H ∨ (7,true)∈S) ∧ (25∈H ∨ (25,true)∈S) ∧
    (∀ i : Fin 11, coatomMask i∈H)

instance (H : List ℕ) (S : List (ℕ×Bool)) : Decidable (overlapRowLegal H S) := by
  unfold overlapRowLegal
  infer_instance

def denseLegal {n : ℕ} (H : List ℕ) (S : List (ℕ×Bool)) : DenseLPRow n → Prop
  | .core r => strongLegal H S r
  | .ekr u r C => u<2^n ∧ r≤rank n u/2 ∧
      (∀ a∈C, a<2^n ∧ a|||u=u ∧ rank n a+r=rank n u)
  | .guard i j k | .credit i j k => i≠j ∧ i≠k ∧ j≠k
  | .triple i j k => i≠j ∧ i≠k ∧ j≠k ∧
      (tripleAnchorMask i j k ∈ H ∨ (tripleAnchorMask i j k,true) ∈ S)
  | .overlap5 | .overlapBonus => n=11 ∧ overlapRowLegal H S

instance {n : ℕ} (H : List ℕ) (S : List (ℕ×Bool)) (r : DenseLPRow n) :
    Decidable (denseLegal H S r) := by
  cases r <;> unfold denseLegal <;> infer_instance

def denseCoeff {n : ℕ} : DenseLPRow n → ℕ → ℤ
  | .core r => strongCoeff r
  | .ekr u r C => commonEKRCoeff C.toFinset u ((rank n u-1).choose (r-1))
  | .guard i j k => tripleGuardCoeff i j k
  | .credit i j k => tripleCreditCoeff i j k
  | .triple i j k => tripleFixedCoeff i j k
  | .overlap5 => overlapFiveCoeff
  | .overlapBonus => overlapFiveBonusCoeff

def denseRhs {n : ℕ} : DenseLPRow n → ℤ
  | .core r => strongRhs r
  | .ekr u r _ => ((rank n u-1).choose (r-1):ℤ)
  | .guard .. | .credit .. | .triple .. | .overlap5 => 0
  | .overlapBonus => -82

theorem denseLPRow_valid {n s H S} (M : ShapeLPModel n s H S)
    (r : DenseLPRow n) (h : denseLegal H S r) :
    lpEval n M.v (denseCoeff r) ≤ denseRhs r := by
  cases r with
  | core r => exact strongLPRow_valid M r h
  | ekr u r C =>
    obtain ⟨upper,small,rest⟩ := h
    refine lpCommonEKR_rowValid M C.toFinset u r upper small ?_
    simpa using rest
  | guard i j k => exact lpTripleGuard_rowValid M i j k h.1 h.2.1 h.2.2
  | credit i j k => exact lpTripleCredit_rowValid M i j k h.1 h.2.1 h.2.2
  | triple i j k => exact lpFixedTriple_rowValid M i j k h.1 h.2.1 h.2.2.1 h.2.2.2
  | overlap5 =>
    obtain ⟨eq,l,r,c⟩ := h
    subst n
    have one (a : ℕ) (inF : a∈H ∨ (a,true)∈S) : M.v a=1 :=
      inF.elim (fun h => M.known _ h) (fun h => M.fixed _ true h)
    exact lp_overlap_five_model M (one _ l) (one _ r) (fun i => M.known _ (c _))
  | overlapBonus =>
    obtain ⟨eq,l,r,c⟩ := h
    subst n
    have one (a : ℕ) (inF : a∈H ∨ (a,true)∈S) : M.v a=1 :=
      inF.elim (fun h => M.known _ h) (fun h => M.fixed _ true h)
    exact lp_overlap_bonus_model M (one _ l) (one _ r) (fun i => M.known _ (c i))

abbrev DenseLPCombo (n : ℕ) := List (ℕ × DenseLPRow n)

def denseComboCoeff {n : ℕ} (L : DenseLPCombo n) (a : ℕ) : ℤ :=
  (L.map (fun q => (q.1:ℤ) * denseCoeff q.2 a)).sum

def denseComboRhs {n : ℕ} (L : DenseLPCombo n) : ℤ :=
  (L.map (fun q => (q.1:ℤ) * denseRhs q.2)).sum

def denseNetLower {n : ℕ} (s : OmissionShape) (L : DenseLPCombo n) : ℤ :=
  ∑ a ∈ (range (2^n)).filter (fun a => shapeLPSlot n s a), min 0 (denseComboCoeff L a)

def densePass {n : ℕ} (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : DenseLPCombo n) : Prop :=
  (∀ r∈L, denseLegal H S r.2) ∧ denseComboRhs L < denseNetLower s L

private theorem lpEval_denseCombo {n : ℕ} (v : ℕ → ℤ) (L : DenseLPCombo n) :
    lpEval n v (denseComboCoeff L) = (L.map (fun b => (b.1:ℤ)*lpEval n v (denseCoeff b.2))).sum := by
  induction L with
  | nil => simp [lpEval,denseComboCoeff]
  | cons r L ih =>
    change (∑ a ∈ range (2^n), ((r.1:ℤ)*denseCoeff r.2 a + denseComboCoeff L a)*v a) =
      (r.1:ℤ)*lpEval n v (denseCoeff r.2) + (L.map (fun b => (b.1:ℤ)*lpEval n v (denseCoeff b.2))).sum
    rw [← ih]
    simp only [lpEval,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem denseLP_check_sound {n s H S} (L : DenseLPCombo n) (h : densePass s H S L)
    (M : ShapeLPModel n s H S) : False := by
  have upper : lpEval n M.v (denseComboCoeff L) ≤ denseComboRhs L := by
    rw [lpEval_denseCombo]
    have rows := h.1
    clear h
    induction L with
    | nil => simp [denseComboRhs]
    | cons a L ih =>
      have r := denseLPRow_valid M a.2 (rows a List.mem_cons_self)
      have q := ih (fun b h => rows b (List.mem_cons_of_mem a h))
      have c := mul_le_mul_of_nonneg_left r (show 0 ≤ (a.1:ℤ) from Int.natCast_nonneg _)
      exact add_le_add c q
  have lower : denseNetLower s L ≤ lpEval n M.v (denseComboCoeff L) := by
    unfold denseNetLower lpEval
    rw [sum_filter]
    apply sum_le_sum
    intro a _
    cases h' : shapeLPSlot n s a
    · simp [M.zero a h']
    · simp only [reduceIte]
      rcases M.binary a with e|e
      · rw [e,mul_zero]
        exact min_le_left ..
      · rw [e,mul_one]
        exact min_le_right ..
  exact (not_lt_of_ge (lower.trans upper)) h.2

#print axioms denseLP_check_sound
end UnionClosedBoundary.FiniteMask
