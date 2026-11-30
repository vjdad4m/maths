import CardinalityFiniteOmissionShape

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

def rank (n a : ℕ) : ℕ := (decode n a).card

def singletonMaskScore {n : ℕ} (i : Fin n) (a : ℕ) : ℤ :=
  if a.testBit i.val then (rank n a : ℤ) else -((rank n a : ℤ)+1)

def shapeLPSlot (n : ℕ) (s : OmissionShape) (a : ℕ) : Bool :=
  a == 0 || (decide (3 ≤ rank n a) && allowsShape n s a)

def indicator (i j : ℕ) : ℤ := if i=j then 1 else 0

inductive ShapeLPRow (n : ℕ)
  | unit (a : ℕ)
  | union (a b : ℕ)
  | score (i : Fin n)
  | known (a : ℕ)
  | fixed (a : ℕ) (v : Bool)
  deriving Repr

def lpRowCoeff {n : ℕ} : ShapeLPRow n → ℕ → ℤ
  | .unit a, j => indicator a j
  | .union a b, j => indicator a j + indicator b j - indicator (a ||| b) j
  | .score i, j => singletonMaskScore i j
  | .known a, j => -indicator a j
  | .fixed a v, j => if v then -indicator a j else indicator a j

def lpRowRhs {n : ℕ} : ShapeLPRow n → ℤ
  | .unit _ => 1
  | .union _ _ => 1
  | .score _ => -1
  | .known _ => -1
  | .fixed _ v => if v then -1 else 0

def lpRowLegal {n : ℕ} (H : List ℕ) (S : List (ℕ × Bool)) : ShapeLPRow n → Bool
  | .unit a => decide (a < 2^n)
  | .union a b => decide (a < 2^n ∧ b < 2^n)
  | .score _ => true
  | .known a => decide (a < 2^n) && H.contains a
  | .fixed a v => decide (a < 2^n) && S.contains (a,v)

abbrev ShapeLPCombo (n : ℕ) := List (ℕ × ShapeLPRow n)

def lpComboCoeff {n : ℕ} (L : ShapeLPCombo n) (a : ℕ) : ℤ :=
  (L.map (fun b => (b.1:ℤ)*lpRowCoeff b.2 a)).sum

def lpComboRhs {n : ℕ} (L : ShapeLPCombo n) : ℤ :=
  (L.map (fun b => (b.1:ℤ)*lpRowRhs b.2)).sum

def lpNetLower {n : ℕ} (s : OmissionShape) (L : ShapeLPCombo n) : ℤ :=
  ∑ a ∈ (range (2^n)).filter (fun a => shapeLPSlot n s a), min 0 (lpComboCoeff L a)

def lpPass {n : ℕ} (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo n) : Prop :=
  L.all (fun b => lpRowLegal H S b.2) = true ∧ lpComboRhs L < lpNetLower s L

instance {n : ℕ} (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool)) (L : ShapeLPCombo n) :
    Decidable (lpPass s H S L) := by unfold lpPass; infer_instance

def lpEval (n : ℕ) (v : ℕ → ℤ) (w : ℕ → ℤ) : ℤ := ∑ a ∈ range (2^n), w a * v a

structure ShapeLPModel (n : ℕ) (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool)) where
  v : ℕ → ℤ
  binary : ∀ a, v a=0 ∨ v a=1
  zero : ∀ a, shapeLPSlot n s a=false → v a=0
  closed : ∀ a b, a<2^n → b<2^n → v a+v b-v (a ||| b)≤1
  known : ∀ a∈H, v a=1
  bad : ∀ i : Fin n, lpEval n v (singletonMaskScore i)≤ -1
  fixed : ∀ a b, (a,b)∈S → v a = if b then 1 else 0

private theorem lpEval_indicator {n : ℕ} (v : ℕ → ℤ) (a : ℕ) (h : a<2^n) : lpEval n v (indicator a) = v a := by
  classical
  unfold lpEval indicator
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq,if_pos (mem_range.mpr h)]

private theorem lpEval_negative {n : ℕ} (v w : ℕ → ℤ) : lpEval n v (fun a => -w a) = -(lpEval n v w) := by
  unfold lpEval
  simp only [neg_mul,sum_neg_distrib]

private theorem lpEval_union {n : ℕ} (v : ℕ → ℤ) (a b : ℕ) (ha : a<2^n) (hb : b<2^n) :
    lpEval n v (lpRowCoeff (n := n) (.union a b)) = v a+v b-v (a ||| b) := by
  have u : a ||| b < 2^n := Nat.or_lt_two_pow (n := n) ha hb
  have ea := lpEval_indicator v a ha
  have eb := lpEval_indicator v b hb
  have ec := lpEval_indicator v (a ||| b) u
  unfold lpEval at *
  simp only [lpRowCoeff,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ea,eb,ec]

theorem shapeLPModel_rowValid {n s H S}
    (M : ShapeLPModel n s H S) (r : ShapeLPRow n) (h : lpRowLegal H S r=true) :
    lpEval n M.v (lpRowCoeff r) ≤ lpRowRhs r := by
  cases r with
  | unit a =>
    change decide (a<2^n)=true at h
    change lpEval n M.v (indicator a)≤1
    rw [lpEval_indicator _ _ (of_decide_eq_true h)]
    rcases M.binary a with e|e <;> omega
  | union a b =>
    have q : a<2^n ∧ b<2^n := of_decide_eq_true h
    rw [lpEval_union _ _ _ q.1 q.2]
    exact M.closed a b q.1 q.2
  | score i => exact M.bad i
  | known a =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    change lpEval n M.v (fun j => -indicator a j) ≤ -1
    rw [lpEval_negative,lpEval_indicator _ _ (of_decide_eq_true h₀),M.known _ (List.contains_iff_mem.mp h₁)]
  | fixed a b =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    have e := M.fixed a b (List.contains_iff_mem.mp h₁)
    cases b
    · change lpEval n M.v (indicator a) ≤ 0
      rw [lpEval_indicator _ _ (of_decide_eq_true h₀),e]
      decide
    · change lpEval n M.v (fun j => -indicator a j) ≤ -1
      rw [lpEval_negative,lpEval_indicator _ _ (of_decide_eq_true h₀),e]
      decide

private theorem lpEval_combo {n : ℕ} (v : ℕ → ℤ) (L : ShapeLPCombo n) :
    lpEval n v (lpComboCoeff L) = (L.map (fun b => (b.1:ℤ)*lpEval n v (lpRowCoeff b.2))).sum := by
  induction L with
  | nil => simp [lpEval,lpComboCoeff]
  | cons r L ih =>
    change (∑ a ∈ range (2^n), ((r.1:ℤ)*lpRowCoeff r.2 a + lpComboCoeff L a)*v a) =
      (r.1:ℤ)*lpEval n v (lpRowCoeff r.2) + (L.map (fun b => (b.1:ℤ)*lpEval n v (lpRowCoeff b.2))).sum
    rw [← ih]
    simp only [lpEval,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem shapeLP_check_sound {n s H S} (L : ShapeLPCombo n) (h : lpPass s H S L)
    (M : ShapeLPModel n s H S) : False := by
  have upper : lpEval n M.v (lpComboCoeff L) ≤ lpComboRhs L := by
    rw [lpEval_combo]
    have rows := List.all_eq_true.mp h.1
    clear h
    induction L with
    | nil => simp [lpComboRhs]
    | cons a L ih =>
      have r := shapeLPModel_rowValid M a.2 (rows a List.mem_cons_self)
      have q := ih (fun b h => rows b (List.mem_cons_of_mem a h))
      have c := mul_le_mul_of_nonneg_left r (show 0 ≤ (a.1:ℤ) from Int.natCast_nonneg _)
      exact add_le_add c q
  have lower : lpNetLower s L ≤ lpEval n M.v (lpComboCoeff L) := by
    unfold lpNetLower lpEval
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

#print axioms shapeLP_check_sound
end UnionClosedBoundary.FiniteMask
