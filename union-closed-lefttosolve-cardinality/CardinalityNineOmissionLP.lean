import CardinalityNineOmissionCutScores

namespace UnionClosedBoundary.NineMask
open Finset

def shapeLPSlot (s : OmissionShape) (a : ℕ) : Bool :=
  a == 0 || (decide (3 ≤ width a) && shapeAllows s a)

def indicator (i j : ℕ) : ℤ := if i=j then 1 else 0

inductive ShapeLPRow
  | unit (a : ℕ)
  | union (a b : ℕ)
  | score (i : Fin 9)
  | known (a : ℕ)
  | rank (r : ℕ)
  | fixed (a : ℕ) (v : Bool)
  deriving Repr

def lpRankMinimum (sMin r : ℕ) : ℕ :=
  if r=5 then 1 else if r=6 then sMin else if r=7 then 2 else 0

def lpRowCoeff : ShapeLPRow → ℕ → ℤ
  | .unit a, j => indicator a j
  | .union a b, j => indicator a j + indicator b j - indicator (a ||| b) j
  | .score i, j => singletonMaskScore i j
  | .known a, j => -indicator a j
  | .rank r, j => if width j=r then -1 else 0
  | .fixed a v, j => if v then -indicator a j else indicator a j

def lpRowRhs (sMin : ℕ) : ShapeLPRow → ℤ
  | .unit _ => 1
  | .union _ _ => 1
  | .score _ => -1
  | .known _ => -1
  | .rank r => -(lpRankMinimum sMin r : ℤ)
  | .fixed _ v => if v then -1 else 0

def lpRowLegal (H : List ℕ) (S : List (ℕ × Bool)) : ShapeLPRow → Bool
  | .unit a => decide (a < 512)
  | .union a b => decide (a < 512 ∧ b < 512)
  | .score _ => true
  | .known a => decide (a < 512) && H.contains a
  | .rank _ => true
  | .fixed a v => decide (a < 512) && S.contains (a,v)

abbrev ShapeLPCombo := List (ℕ × ShapeLPRow)

def lpComboCoeff (L : ShapeLPCombo) (a : ℕ) : ℤ :=
  (L.map (fun b => (b.1:ℤ)*lpRowCoeff b.2 a)).sum

def lpComboRhs (sMin : ℕ) (L : ShapeLPCombo) : ℤ :=
  (L.map (fun b => (b.1:ℤ)*lpRowRhs sMin b.2)).sum

def lpNetLower (s : OmissionShape) (L : ShapeLPCombo) : ℤ :=
  ∑ a ∈ (range 512).filter (fun a => shapeLPSlot s a), min 0 (lpComboCoeff L a)

def lpPass (s : OmissionShape) (H : List ℕ) (sMin : ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo) : Prop :=
  L.all (fun b => lpRowLegal H S b.2) = true ∧ lpComboRhs sMin L < lpNetLower s L

instance (s : OmissionShape) (H : List ℕ) (sMin : ℕ) (S : List (ℕ×Bool)) (L : ShapeLPCombo) :
    Decidable (lpPass s H sMin S L) := by unfold lpPass; infer_instance

def lpEval (v : ℕ → ℤ) (w : ℕ → ℤ) : ℤ := ∑ a ∈ range 512, w a * v a

structure ShapeLPModel (s : OmissionShape) (H : List ℕ) (sMin : ℕ) (S : List (ℕ×Bool)) where
  v : ℕ → ℤ
  binary : ∀ a, v a=0 ∨ v a=1
  zero : ∀ a, shapeLPSlot s a=false → v a=0
  closed : ∀ a b, a<512 → b<512 → v a+v b-v (a ||| b)≤1
  known : ∀ a∈H, v a=1
  bad : ∀ i : Fin 9, lpEval v (singletonMaskScore i)≤ -1
  ranks : ∀ r : ℕ, (lpRankMinimum sMin r : ℤ) ≤ ∑ a ∈ (range 512).filter (fun a => width a=r), v a
  fixed : ∀ a b, (a,b)∈S → v a = if b then 1 else 0

private theorem lpEval_indicator (v : ℕ → ℤ) (a : ℕ) (h : a<512) : lpEval v (indicator a) = v a := by
  classical
  unfold lpEval indicator
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq,if_pos (mem_range.mpr h)]

private theorem lpEval_negative (v w : ℕ → ℤ) : lpEval v (fun a => -w a) = -(lpEval v w) := by
  unfold lpEval
  simp only [neg_mul,sum_neg_distrib]

private theorem lpEval_union (v : ℕ → ℤ) (a b : ℕ) (ha : a<512) (hb : b<512) :
    lpEval v (lpRowCoeff (.union a b)) = v a+v b-v (a ||| b) := by
  have u : a ||| b < 512 := Nat.or_lt_two_pow (n := 9) ha hb
  have ea := lpEval_indicator v a ha
  have eb := lpEval_indicator v b hb
  have ec := lpEval_indicator v (a ||| b) u
  unfold lpEval at *
  simp only [lpRowCoeff,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ea,eb,ec]

private theorem lpEval_rank (v : ℕ → ℤ) (r : ℕ) :
    lpEval v (lpRowCoeff (.rank r)) = -(∑ a ∈ (range 512).filter (fun a => width a=r), v a) := by
  classical
  simp only [lpEval,lpRowCoeff,ite_mul,neg_mul,one_mul,zero_mul,← sum_filter,sum_neg_distrib]

theorem shapeLPModel_rowValid {s H sMin S}
    (M : ShapeLPModel s H sMin S) (r : ShapeLPRow) (h : lpRowLegal H S r=true) :
    lpEval M.v (lpRowCoeff r) ≤ lpRowRhs sMin r := by
  cases r with
  | unit a =>
    change decide (a<512)=true at h
    change lpEval M.v (indicator a)≤1
    rw [lpEval_indicator _ _ (of_decide_eq_true h)]
    rcases M.binary a with e|e <;> omega
  | union a b =>
    have q : a<512 ∧ b<512 := of_decide_eq_true h
    rw [lpEval_union _ _ _ q.1 q.2]
    exact M.closed a b q.1 q.2
  | score i => exact M.bad i
  | known a =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    change lpEval M.v (fun j => -indicator a j) ≤ -1
    rw [lpEval_negative,lpEval_indicator _ _ (of_decide_eq_true h₀),M.known _ (List.contains_iff_mem.mp h₁)]
  | rank r =>
    rw [lpEval_rank]
    exact neg_le_neg (M.ranks r)
  | fixed a b =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    have e := M.fixed a b (List.contains_iff_mem.mp h₁)
    cases b
    · change lpEval M.v (indicator a) ≤ 0
      rw [lpEval_indicator _ _ (of_decide_eq_true h₀),e]
      decide
    · change lpEval M.v (fun j => -indicator a j) ≤ -1
      rw [lpEval_negative,lpEval_indicator _ _ (of_decide_eq_true h₀),e]
      decide

private theorem lpEval_combo (v : ℕ → ℤ) (L : ShapeLPCombo) :
    lpEval v (lpComboCoeff L) = (L.map (fun b => (b.1:ℤ)*lpEval v (lpRowCoeff b.2))).sum := by
  induction L with
  | nil => simp [lpEval,lpComboCoeff]
  | cons r L ih =>
    change (∑ a ∈ range 512, ((r.1:ℤ)*lpRowCoeff r.2 a + lpComboCoeff L a)*v a) =
      (r.1:ℤ)*lpEval v (lpRowCoeff r.2) + (L.map (fun b => (b.1:ℤ)*lpEval v (lpRowCoeff b.2))).sum
    rw [← ih]
    simp only [lpEval,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem shapeLP_check_sound {s H sMin S} (L : ShapeLPCombo) (h : lpPass s H sMin S L)
    (M : ShapeLPModel s H sMin S) : False := by
  have upper : lpEval M.v (lpComboCoeff L) ≤ lpComboRhs sMin L := by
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
  have lower : lpNetLower s L ≤ lpEval M.v (lpComboCoeff L) := by
    unfold lpNetLower lpEval
    rw [sum_filter]
    apply sum_le_sum
    intro a _
    cases h' : shapeLPSlot s a
    · simp [M.zero a h']
    · simp only [reduceIte]
      rcases M.binary a with e|e
      · rw [e,mul_zero]
        exact min_le_left ..
      · rw [e,mul_one]
        exact min_le_right ..
  exact (not_lt_of_ge (lower.trans upper)) h.2

#print axioms shapeLP_check_sound
end UnionClosedBoundary.NineMask
