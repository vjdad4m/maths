import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Scalar spherical functions of the three-regular tree
Bounds for any real spectral parameter.
-/
namespace Erdos64.Tree
noncomputable section

def eta : ℝ := 10/13
def delta : ℝ := 49/50

theorem eta_pos : 0 < eta := by norm_num [eta]
theorem delta_pos : 0 < delta := by norm_num [delta]

def Q (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => (3*x*Q x (n+1)-Q x n)/2

theorem neg (x : ℝ) (n : ℕ) : Q (-x) n = (-1)^n * Q x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Q]
  | one => simp [Q]
  | more n h k =>
    rw [Q,Q,h,k,pow_succ _ (n+1),pow_succ _ n]
    ring

theorem invariant (x : ℝ) (n : ℕ) :
    4*(Q x (n+1))^2 - 6*x*Q x (n+1)*Q x n + 2*(Q x n)^2 =
      2*(1-x^2)*(1/2)^n := by
  induction n with
  | zero => simp [Q]; ring
  | succ n ih =>
    rw [Q,pow_succ (1/2:ℝ) n]
    linarith

theorem envelope {x t : ℝ} (ht : |t| ≤ 3/4)
    (diff : ∀ n : ℕ, |Q x (n+1) - t*Q x n| ≤ (3/4)^(n+1)) (n : ℕ) :
    |Q x n| ≤ 40 * eta^n := by
  induction n with
  | zero => norm_num [Q]
  | succ n ih =>
    have hh : (3/4:ℝ)^(n+1) ≤ eta^n * (3/4) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by norm_num [eta]) n) (by norm_num)
    have hv := mul_le_mul ht ih (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hv
    have hu := abs_add_le (Q x (n+1)-t*Q x n) (t*Q x n)
    rw [sub_add_cancel] at hu
    rw [pow_succ]
    have hn := pow_nonneg eta_pos.le n
    unfold eta at *
    linarith [diff n]

theorem complex_roots {x : ℝ} (hx : 0 ≤ x) (le : x ≤ 1) (disc : 9*x^2 ≤ 8) (n : ℕ) :
    |Q x n| ≤ 40 * eta^n := by
  apply envelope (t := 3*x/4) (by rw [abs_of_nonneg (by positivity)]; linarith) _ n
  intro j
  have inv := invariant x j
  have p := mul_le_mul_of_nonneg_right disc (sq_nonneg (Q x j))
  have p' := mul_le_mul_of_nonneg_right (sq_nonneg x) (by positivity : 0 ≤ (1/2:ℝ)^j)
  have h1 : (Q x (j+1) - 3*x/4*Q x j)^2 ≤ (1/2:ℝ)^(j+1) := by
    rw [pow_succ (1/2:ℝ) j]
    linarith
  have h2 : (1/2:ℝ)^(j+1) ≤ ((3/4:ℝ)^(j+1))^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact le_of_sq_le_sq (by rw [sq_abs]; exact h1.trans h2) (by positivity)

structure Roots (x b c : ℝ) : Prop where
  sum : b+c = 3*x/2
  prod : b*c = 1/2
  low : 0 ≤ c
  order : c ≤ b

theorem roots {x : ℝ} (hx : 0 ≤ x) (disc : 8 ≤ 9*x^2) :
    ∃ b c, Roots x b c := by
  let d := Real.sqrt (9*x^2-8)
  have h0 : 0 ≤ d := Real.sqrt_nonneg _
  have h1 : d^2 = 9*x^2-8 := Real.sq_sqrt (by linarith)
  refine ⟨(3*x+d)/4,(3*x-d)/4,by ring,by linarith,?_,by linarith⟩
  · have hh : d ≤ 3*x := le_of_sq_le_sq (by linarith) (by positivity)
    linarith

variable {x b c : ℝ}

theorem residual (h : Roots x b c) (n : ℕ) :
    Q x (n+1) - b*Q x n = c^n*(x-b) := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    rw [Q,pow_succ c n]
    have f : (b+c) * Q x (n+1) = 3*x/2 * Q x (n+1) := by rw [h.sum]
    have g : b*c * Q x n = 1/2 * Q x n := by rw [h.prod]
    have k : (Q x (n+1) - b*Q x n) * c = c^n*(x-b) * c := by rw [ih]
    linarith

theorem small_roots (h : Roots x b c) (hb : b ≤ 3/4) (n : ℕ) :
    |Q x n| ≤ 40 * eta^n := by
  apply envelope (t := b) (by rw [abs_of_nonneg (h.low.trans h.order)]; exact hb) _ n
  intro j
  rw [residual h,abs_mul,abs_pow,abs_of_nonneg h.low,pow_succ]
  have hx : |x-b| ≤ 3/4 := abs_le.mpr (by constructor <;> linarith [h.sum,h.low,h.order])
  exact mul_le_mul (pow_le_pow_left₀ h.low (h.order.trans hb) j) hx (abs_nonneg _)
    (by positivity)


theorem big_roots (h : Roots x b c) (hb : 3/4 ≤ b) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 4 ∧ ∀ n : ℕ, |Q x n - a*b^n| ≤ 40 * eta^n := by
  have hc : c ≤ 2/3 := by nlinarith [h.prod,h.low]
  have hbc : 0 < b-c := by linarith
  let a := (x-c)/(b-c)
  have hlo : 0 ≤ a := by
    exact div_nonneg (by linarith [h.sum,h.low,h.order]) hbc.le
  have hhi : a ≤ 4 := by
    apply (div_le_iff₀ hbc).mpr
    linarith [h.sum]
  have ha : a*(b-c) = x-c := div_mul_cancel₀ _ hbc.ne'
  have eq (n : ℕ) : Q x n = a*b^n + (1-a)*c^n := by
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      rw [pow_succ b n,pow_succ c n]
      have h1 := residual h n
      rw [ih] at h1
      have h2 : a*(b-c)*c^n = (x-c)*c^n := by rw [ha]
      linarith
  refine ⟨a,hlo,hhi,?_⟩
  intro n
  rw [eq,add_sub_cancel_left,abs_mul,abs_pow,abs_of_nonneg h.low]
  exact mul_le_mul (abs_le.mpr (by constructor <;> linarith))
    (pow_le_pow_left₀ h.low (by unfold eta; linarith) n) (pow_nonneg h.low n) (by norm_num)

theorem atom_nonneg (hx : 0 ≤ x) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 4 ∧ 3/4 ≤ b ∧
      ∀ n : ℕ, |Q x n - a*b^n| ≤ 40 * eta^n := by
  rcases le_total (9*x^2) 8 with h|h
  · exact ⟨0,1,by norm_num,by norm_num,by norm_num,fun n => by
      simpa only [zero_mul,sub_zero] using complex_roots hx (by nlinarith) h n⟩
  obtain ⟨b,c,hbc⟩ := roots hx h
  rcases le_total b (3/4) with hb|hb
  · exact ⟨0,1,by norm_num,by norm_num,by norm_num,fun n => by
      simpa only [zero_mul,sub_zero] using small_roots hbc hb n⟩
  obtain ⟨a,ha,ha',hh⟩ := big_roots hbc hb
  exact ⟨a,b,by linarith,ha',hb,hh⟩

theorem atom (x : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 4 ∧ 3/4 ≤ b ∧
      (∀ n : ℕ, Q x n ≤ a*b^n + 40 * eta^n) ∧
      (∀ n : ℕ, a*b^(2*n) ≤ Q x (2*n) + 40 * eta^(2*n)) := by
  obtain ⟨a,b,ha,ha',hb,h⟩ := atom_nonneg (abs_nonneg x)
  refine ⟨a,b,ha,ha',hb,?_,?_⟩
  · intro n
    have hh := abs_le.mp (h n)
    rcases le_total 0 x with hs|hs
    · rw [abs_of_nonneg hs] at hh
      linarith
    rw [abs_of_nonpos hs,neg] at hh
    have he := neg_one_pow_eq_or ℝ n
    rcases he with he | he
    · rw [he] at hh; linarith
    · rw [he] at hh
      have hn : 0 ≤ a*b^n := mul_nonneg ha (pow_nonneg (by linarith) _)
      linarith
  · intro n
    have hh := (abs_le.mp (h (2*n))).1
    rcases le_total 0 x with hs|hs
    · rw [abs_of_nonneg hs] at hh; linarith
    rw [abs_of_nonpos hs,neg,pow_mul] at hh
    norm_num at hh
    simpa only [← pow_mul] using hh

end
end Erdos64.Tree
