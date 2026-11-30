import CardinalityElevenLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

def upperIndicator (i j : ℕ) : ℤ := if i=j then 1 else 0

/-- Five optional points on top of a mandatory six-point block. -/
def sixUpperScore (i : ℕ) (a : ℕ) : ℤ :=
  let r := (rank10Quick a : ℤ)+6
  if a.testBit i then r else -(r+1)

def sixUpperKnown : List ℕ := [31,30,29,27,23,15]

inductive SixUpperRow
  | unit (a : ℕ)
  | union (a b : ℕ)
  | score (i : Fin 4)
  | known (a : ℕ)
  | fixed (a : ℕ) (v : Bool)
  deriving Repr

def sixUpperCoeff : SixUpperRow → ℕ → ℤ
  | .unit a, j => upperIndicator a j
  | .union a b, j => upperIndicator a j + upperIndicator b j - upperIndicator (a ||| b) j
  | .score i, j => sixUpperScore i.val j
  | .known a, j => -upperIndicator a j
  | .fixed a v, j => if v then -upperIndicator a j else upperIndicator a j

def sixUpperRhs : SixUpperRow → ℤ
  | .unit _ => 1
  | .union _ _ => 1
  | .score _ => -1
  | .known _ => -1
  | .fixed _ v => if v then -1 else 0

def sixUpperLegal (S : List (ℕ × Bool)) : SixUpperRow → Bool
  | .unit a => decide (a < 32)
  | .union a b => decide (a < 32 ∧ b < 32)
  | .score _ => true
  | .known a => decide (a < 32) && sixUpperKnown.contains a
  | .fixed a v => decide (a < 32) && S.contains (a,v)

abbrev SixUpperCombo := List (ℕ × SixUpperRow)

def sixUpperComboCoeff (L : SixUpperCombo) (a : ℕ) : ℤ :=
  (L.map (fun b => (b.1:ℤ)*sixUpperCoeff b.2 a)).sum

def sixUpperComboRhs (L : SixUpperCombo) : ℤ :=
  (L.map (fun b => (b.1:ℤ)*sixUpperRhs b.2)).sum

def sixUpperMin (L : SixUpperCombo) : ℤ :=
  ∑ a ∈ range 32, min 0 (sixUpperComboCoeff L a)

def sixUpperPass (S : List (ℕ×Bool))
    (L : SixUpperCombo) : Prop :=
  L.all (fun b => sixUpperLegal S b.2) = true ∧ sixUpperComboRhs L < sixUpperMin L

instance (S : List (ℕ×Bool)) (L : SixUpperCombo) :
    Decidable (sixUpperPass S L) := by unfold sixUpperPass; infer_instance

def sixUpperEval (v : ℕ → ℤ) (w : ℕ → ℤ) : ℤ := ∑ a ∈ range 32, w a * v a

structure SixUpperModel (S : List (ℕ×Bool)) where
  v : ℕ → ℤ
  binary : ∀ a, v a=0 ∨ v a=1
  closed : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1
  known : ∀ a∈sixUpperKnown, v a=1
  bad : ∀ i : Fin 4, sixUpperEval v (sixUpperScore i.val)≤ -1
  fixed : ∀ a b, (a,b)∈S → v a = if b then 1 else 0

private theorem sixUpperEval_upperIndicator (v : ℕ → ℤ) (a : ℕ) (h : a<32) : sixUpperEval v (upperIndicator a) = v a := by
  classical
  unfold sixUpperEval upperIndicator
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq,if_pos (mem_range.mpr h)]

private theorem sixUpperEval_negative (v w : ℕ → ℤ) : sixUpperEval v (fun a => -w a) = -(sixUpperEval v w) := by
  unfold sixUpperEval
  simp only [neg_mul,sum_neg_distrib]

private theorem sixUpperEval_union (v : ℕ → ℤ) (a b : ℕ) (ha : a<32) (hb : b<32) :
    sixUpperEval v (sixUpperCoeff (.union a b)) = v a+v b-v (a ||| b) := by
  have u : a ||| b < 32 := Nat.or_lt_two_pow (n := 5) ha hb
  have ea := sixUpperEval_upperIndicator v a ha
  have eb := sixUpperEval_upperIndicator v b hb
  have ec := sixUpperEval_upperIndicator v (a ||| b) u
  unfold sixUpperEval at *
  simp only [sixUpperCoeff,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ea,eb,ec]

theorem sixUpperModel_rowValid {S : List (ℕ×Bool)}
    (M : SixUpperModel S) (r : SixUpperRow) (h : sixUpperLegal S r=true) :
    sixUpperEval M.v (sixUpperCoeff r) ≤ sixUpperRhs r := by
  cases r with
  | unit a =>
    change decide (a<32)=true at h
    change sixUpperEval M.v (upperIndicator a)≤1
    rw [sixUpperEval_upperIndicator _ _ (of_decide_eq_true h)]
    rcases M.binary a with e|e <;> omega
  | union a b =>
    have q : a<32 ∧ b<32 := of_decide_eq_true h
    rw [sixUpperEval_union _ _ _ q.1 q.2]
    exact M.closed a b q.1 q.2
  | score i => exact M.bad i
  | known a =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    change sixUpperEval M.v (fun j => -upperIndicator a j) ≤ -1
    rw [sixUpperEval_negative,sixUpperEval_upperIndicator _ _ (of_decide_eq_true h₀),M.known _ (List.contains_iff_mem.mp h₁)]
  | fixed a b =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    have e := M.fixed a b (List.contains_iff_mem.mp h₁)
    cases b
    · change sixUpperEval M.v (upperIndicator a) ≤ 0
      rw [sixUpperEval_upperIndicator _ _ (of_decide_eq_true h₀),e]
      decide
    · change sixUpperEval M.v (fun j => -upperIndicator a j) ≤ -1
      rw [sixUpperEval_negative,sixUpperEval_upperIndicator _ _ (of_decide_eq_true h₀),e]
      decide

private theorem sixUpperEval_combo (v : ℕ → ℤ) (L : SixUpperCombo) :
    sixUpperEval v (sixUpperComboCoeff L) = (L.map (fun b => (b.1:ℤ)*sixUpperEval v (sixUpperCoeff b.2))).sum := by
  induction L with
  | nil => simp [sixUpperEval,sixUpperComboCoeff]
  | cons r L ih =>
    change (∑ a ∈ range 32, ((r.1:ℤ)*sixUpperCoeff r.2 a + sixUpperComboCoeff L a)*v a) =
      (r.1:ℤ)*sixUpperEval v (sixUpperCoeff r.2) + (L.map (fun b => (b.1:ℤ)*sixUpperEval v (sixUpperCoeff b.2))).sum
    rw [← ih]
    simp only [sixUpperEval,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem sixUpper_check_sound {S : List (ℕ×Bool)} (L : SixUpperCombo) (h : sixUpperPass S L)
    (M : SixUpperModel S) : False := by
  have upper : sixUpperEval M.v (sixUpperComboCoeff L) ≤ sixUpperComboRhs L := by
    rw [sixUpperEval_combo]
    have rows := List.all_eq_true.mp h.1
    clear h
    induction L with
    | nil => simp [sixUpperComboRhs]
    | cons a L ih =>
      have r := sixUpperModel_rowValid M a.2 (rows a List.mem_cons_self)
      have q := ih (fun b h => rows b (List.mem_cons_of_mem a h))
      have c := mul_le_mul_of_nonneg_left r (show 0 ≤ (a.1:ℤ) from Int.natCast_nonneg _)
      exact add_le_add c q
  have lower : sixUpperMin L ≤ sixUpperEval M.v (sixUpperComboCoeff L) := by
    unfold sixUpperMin sixUpperEval
    apply sum_le_sum
    intro a _
    rcases M.binary a with e|e
    · rw [e,mul_zero]
      exact min_le_left ..
    · rw [e,mul_one]
      exact min_le_right ..
  exact (not_lt_of_ge (lower.trans upper)) h.2

#print axioms sixUpper_check_sound


end UnionClosedBoundary.FiniteMask
