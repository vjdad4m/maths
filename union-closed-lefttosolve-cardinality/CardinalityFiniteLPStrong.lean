import CardinalityFiniteUnionClique

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
set_option maxHeartbeats 1500000

inductive StrongLPRow (n : ℕ)
  | base (r : ShapeLPRow n)
  | clique (u : ℕ) (C : List ℕ)
  deriving Repr

def strongLegal {n : ℕ} (H : List ℕ) (S : List (ℕ×Bool)) : StrongLPRow n → Prop
  | .base r => lpRowLegal H S r = true
  | .clique u C => u<2^n ∧ (∀ a∈C, a<2^n) ∧
      (∀ a∈C, ∀ b∈C, a≠b → a ||| b = u)

instance {n : ℕ} (H : List ℕ) (S : List (ℕ×Bool)) (r : StrongLPRow n) :
    Decidable (strongLegal H S r) := by
  cases r <;> unfold strongLegal <;> infer_instance

def strongCoeff {n : ℕ} : StrongLPRow n → ℕ → ℤ
  | .base r => lpRowCoeff r
  | .clique u C => commonCliqueCoeff C.toFinset u

def strongRhs {n : ℕ} : StrongLPRow n → ℤ
  | .base r => lpRowRhs r
  | .clique .. => 1

theorem strongLPRow_valid {n s H S} (M : ShapeLPModel n s H S)
    (r : StrongLPRow n) (h : strongLegal H S r) :
    lpEval n M.v (strongCoeff r) ≤ strongRhs r := by
  cases r with
  | base r => exact shapeLPModel_rowValid M r h
  | clique u C =>
    obtain ⟨upper,bound,same⟩ := h
    refine lpCommonClique_rowValid M C.toFinset u upper ?_ ?_
    · simpa using bound
    · simpa using same

abbrev StrongLPCombo (n : ℕ) := List (ℕ × StrongLPRow n)

def strongComboCoeff {n : ℕ} (L : StrongLPCombo n) (a : ℕ) : ℤ :=
  (L.map (fun q => (q.1:ℤ) * strongCoeff q.2 a)).sum

def strongComboRhs {n : ℕ} (L : StrongLPCombo n) : ℤ :=
  (L.map (fun q => (q.1:ℤ) * strongRhs q.2)).sum

def strongNetLower {n : ℕ} (s : OmissionShape) (L : StrongLPCombo n) : ℤ :=
  ∑ a ∈ (range (2^n)).filter (fun a => shapeLPSlot n s a), min 0 (strongComboCoeff L a)

def strongPass {n : ℕ} (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : StrongLPCombo n) : Prop :=
  (∀ r∈L, strongLegal H S r.2) ∧ strongComboRhs L < strongNetLower s L

instance {n : ℕ} (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool)) (L : StrongLPCombo n) :
    Decidable (strongPass s H S L) := by unfold strongPass; infer_instance

private theorem lpEval_strongCombo {n : ℕ} (v : ℕ → ℤ) (L : StrongLPCombo n) :
    lpEval n v (strongComboCoeff L) = (L.map (fun b => (b.1:ℤ)*lpEval n v (strongCoeff b.2))).sum := by
  induction L with
  | nil => simp [lpEval,strongComboCoeff]
  | cons r L ih =>
    change (∑ a ∈ range (2^n), ((r.1:ℤ)*strongCoeff r.2 a + strongComboCoeff L a)*v a) =
      (r.1:ℤ)*lpEval n v (strongCoeff r.2) + (L.map (fun b => (b.1:ℤ)*lpEval n v (strongCoeff b.2))).sum
    rw [← ih]
    simp only [lpEval,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem strongLP_check_sound {n s H S} (L : StrongLPCombo n) (h : strongPass s H S L)
    (M : ShapeLPModel n s H S) : False := by
  have upper : lpEval n M.v (strongComboCoeff L) ≤ strongComboRhs L := by
    rw [lpEval_strongCombo]
    have rows := h.1
    clear h
    induction L with
    | nil => simp [strongComboRhs]
    | cons a L ih =>
      have r := strongLPRow_valid M a.2 (rows a List.mem_cons_self)
      have q := ih (fun b h => rows b (List.mem_cons_of_mem a h))
      have c := mul_le_mul_of_nonneg_left r (show 0 ≤ (a.1:ℤ) from Int.natCast_nonneg _)
      exact add_le_add c q
  have lower : strongNetLower s L ≤ lpEval n M.v (strongComboCoeff L) := by
    unfold strongNetLower lpEval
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

#print axioms strongLP_check_sound
end UnionClosedBoundary.FiniteMask
