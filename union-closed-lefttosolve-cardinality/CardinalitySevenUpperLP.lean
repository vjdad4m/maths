import CardinalityElevenLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 15000
set_option maxHeartbeats 6500000

def sevenUpperIndicator (i j : ℕ) : ℤ := if i=j then 1 else 0

/-- Six optional points on top of a mandatory five-point block. -/
def sevenUpperScore (i : ℕ) (a : ℕ) : ℤ :=
  let r := (rank10Quick a : ℤ)+5
  if a.testBit i then r else -(r+1)

def sevenUpperKnown : List ℕ := [63,62,61,59,55,47,31]

inductive SevenUpperRow
  | unit (a : ℕ)
  | union (a b : ℕ)
  | score (i : Fin 5)
  | known (a : ℕ)
  | fixed (a : ℕ) (v : Bool)
  deriving Repr

def sevenUpperCoeff : SevenUpperRow → ℕ → ℤ
  | .unit a, j => sevenUpperIndicator a j
  | .union a b, j => sevenUpperIndicator a j + sevenUpperIndicator b j - sevenUpperIndicator (a ||| b) j
  | .score i, j => sevenUpperScore i.val j
  | .known a, j => -sevenUpperIndicator a j
  | .fixed a v, j => if v then -sevenUpperIndicator a j else sevenUpperIndicator a j

def sevenUpperRhs : SevenUpperRow → ℤ
  | .unit _ => 1
  | .union _ _ => 1
  | .score _ => -1
  | .known _ => -1
  | .fixed _ v => if v then -1 else 0

def sevenUpperLegal (S : List (ℕ × Bool)) : SevenUpperRow → Bool
  | .unit a => decide (a < 64)
  | .union a b => decide (a < 64 ∧ b < 64)
  | .score _ => true
  | .known a => decide (a < 64) && sevenUpperKnown.contains a
  | .fixed a v => decide (a < 64) && S.contains (a,v)

abbrev SevenUpperCombo := List (ℕ × SevenUpperRow)

def sevenUpperComboCoeff (L : SevenUpperCombo) (a : ℕ) : ℤ :=
  (L.map (fun b => (b.1:ℤ)*sevenUpperCoeff b.2 a)).sum

def sevenUpperComboRhs (L : SevenUpperCombo) : ℤ :=
  (L.map (fun b => (b.1:ℤ)*sevenUpperRhs b.2)).sum

def sevenUpperMin (L : SevenUpperCombo) : ℤ :=
  ∑ a ∈ range 64, min 0 (sevenUpperComboCoeff L a)

def sevenUpperPass (S : List (ℕ×Bool))
    (L : SevenUpperCombo) : Prop :=
  L.all (fun b => sevenUpperLegal S b.2) = true ∧ sevenUpperComboRhs L < sevenUpperMin L

instance (S : List (ℕ×Bool)) (L : SevenUpperCombo) :
    Decidable (sevenUpperPass S L) := by unfold sevenUpperPass; infer_instance

def sevenUpperEval (v : ℕ → ℤ) (w : ℕ → ℤ) : ℤ := ∑ a ∈ range 64, w a * v a

structure SevenUpperModel (S : List (ℕ×Bool)) where
  v : ℕ → ℤ
  binary : ∀ a, v a=0 ∨ v a=1
  closed : ∀ a b, a<64 → b<64 → v a+v b-v (a ||| b)≤1
  known : ∀ a∈sevenUpperKnown, v a=1
  bad : ∀ i : Fin 5, sevenUpperEval v (sevenUpperScore i.val)≤ -1
  fixed : ∀ a b, (a,b)∈S → v a = if b then 1 else 0

private theorem sevenUpperEval_sevenUpperIndicator (v : ℕ → ℤ) (a : ℕ) (h : a<64) : sevenUpperEval v (sevenUpperIndicator a) = v a := by
  classical
  unfold sevenUpperEval sevenUpperIndicator
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq,if_pos (mem_range.mpr h)]

private theorem sevenUpperEval_negative (v w : ℕ → ℤ) : sevenUpperEval v (fun a => -w a) = -(sevenUpperEval v w) := by
  unfold sevenUpperEval
  simp only [neg_mul,sum_neg_distrib]

private theorem sevenUpperEval_union (v : ℕ → ℤ) (a b : ℕ) (ha : a<64) (hb : b<64) :
    sevenUpperEval v (sevenUpperCoeff (.union a b)) = v a+v b-v (a ||| b) := by
  have u : a ||| b < 64 := Nat.or_lt_two_pow (n := 6) ha hb
  have ea := sevenUpperEval_sevenUpperIndicator v a ha
  have eb := sevenUpperEval_sevenUpperIndicator v b hb
  have ec := sevenUpperEval_sevenUpperIndicator v (a ||| b) u
  unfold sevenUpperEval at *
  simp only [sevenUpperCoeff,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ea,eb,ec]

theorem sevenUpperModel_rowValid {S : List (ℕ×Bool)}
    (M : SevenUpperModel S) (r : SevenUpperRow) (h : sevenUpperLegal S r=true) :
    sevenUpperEval M.v (sevenUpperCoeff r) ≤ sevenUpperRhs r := by
  cases r with
  | unit a =>
    change decide (a<64)=true at h
    change sevenUpperEval M.v (sevenUpperIndicator a)≤1
    rw [sevenUpperEval_sevenUpperIndicator _ _ (of_decide_eq_true h)]
    rcases M.binary a with e|e <;> omega
  | union a b =>
    have q : a<64 ∧ b<64 := of_decide_eq_true h
    rw [sevenUpperEval_union _ _ _ q.1 q.2]
    exact M.closed a b q.1 q.2
  | score i => exact M.bad i
  | known a =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    change sevenUpperEval M.v (fun j => -sevenUpperIndicator a j) ≤ -1
    rw [sevenUpperEval_negative,sevenUpperEval_sevenUpperIndicator _ _ (of_decide_eq_true h₀),M.known _ (List.contains_iff_mem.mp h₁)]
  | fixed a b =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    have e := M.fixed a b (List.contains_iff_mem.mp h₁)
    cases b
    · change sevenUpperEval M.v (sevenUpperIndicator a) ≤ 0
      rw [sevenUpperEval_sevenUpperIndicator _ _ (of_decide_eq_true h₀),e]
      decide
    · change sevenUpperEval M.v (fun j => -sevenUpperIndicator a j) ≤ -1
      rw [sevenUpperEval_negative,sevenUpperEval_sevenUpperIndicator _ _ (of_decide_eq_true h₀),e]
      decide

private theorem sevenUpperEval_combo (v : ℕ → ℤ) (L : SevenUpperCombo) :
    sevenUpperEval v (sevenUpperComboCoeff L) = (L.map (fun b => (b.1:ℤ)*sevenUpperEval v (sevenUpperCoeff b.2))).sum := by
  induction L with
  | nil => simp [sevenUpperEval,sevenUpperComboCoeff]
  | cons r L ih =>
    change (∑ a ∈ range 64, ((r.1:ℤ)*sevenUpperCoeff r.2 a + sevenUpperComboCoeff L a)*v a) =
      (r.1:ℤ)*sevenUpperEval v (sevenUpperCoeff r.2) + (L.map (fun b => (b.1:ℤ)*sevenUpperEval v (sevenUpperCoeff b.2))).sum
    rw [← ih]
    simp only [sevenUpperEval,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem sevenUpper_check_sound {S : List (ℕ×Bool)} (L : SevenUpperCombo) (h : sevenUpperPass S L)
    (M : SevenUpperModel S) : False := by
  have upper : sevenUpperEval M.v (sevenUpperComboCoeff L) ≤ sevenUpperComboRhs L := by
    rw [sevenUpperEval_combo]
    have rows := List.all_eq_true.mp h.1
    clear h
    induction L with
    | nil => simp [sevenUpperComboRhs]
    | cons a L ih =>
      have r := sevenUpperModel_rowValid M a.2 (rows a List.mem_cons_self)
      have q := ih (fun b h => rows b (List.mem_cons_of_mem a h))
      have c := mul_le_mul_of_nonneg_left r (show 0 ≤ (a.1:ℤ) from Int.natCast_nonneg _)
      exact add_le_add c q
  have lower : sevenUpperMin L ≤ sevenUpperEval M.v (sevenUpperComboCoeff L) := by
    unfold sevenUpperMin sevenUpperEval
    apply sum_le_sum
    intro a _
    rcases M.binary a with e|e
    · rw [e,mul_zero]
      exact min_le_left ..
    · rw [e,mul_one]
      exact min_le_right ..
  exact (not_lt_of_ge (lower.trans upper)) h.2

#print axioms sevenUpper_check_sound


end UnionClosedBoundary.FiniteMask
