import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Energy of a finite nonbacktracking transition matrix

No regularity or spectral assumptions. Sums are exact real expressions.
-/

namespace Erdos64.Walks
open Finset Matrix
open scoped Classical
noncomputable section
variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev Kernel (S : Type*) := Matrix S S ℝ

structure Balanced (P : Kernel D) : Prop where
  pos : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j = 1
  cols : ∀ j, ∑ i, P i j = 1

variable {P Q : Kernel D}

omit [DecidableEq D] in
theorem Balanced.flip (h : Balanced P) : Balanced Pᵀ :=
  ⟨fun i j => h.pos j i,h.cols,h.rows⟩

omit [DecidableEq D] in
theorem Balanced.comp (h : Balanced P) (g : Balanced Q) : Balanced (P * Q) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (h.pos i k) (g.pos k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum,g.rows,mul_one,h.rows]
  · intro j
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← sum_mul,h.cols,one_mul,g.cols]

theorem Balanced.power (h : Balanced P) (n : ℕ) : Balanced (P^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    constructor
    · intro i j
      rw [Matrix.one_apply]
      split <;> simp
    · intro i; simp [Matrix.one_apply]
    · intro j; simp [Matrix.one_apply]
  | succ n ih => rw [pow_succ]; exact ih.comp h

def energy (X : Kernel D) : ℝ := ∑ i, ∑ j, (X i j)^2

omit [DecidableEq D] in
theorem energy_flip (X : Kernel D) : energy Xᵀ = energy X := by
  simp only [energy,transpose_apply]
  rw [sum_comm]

omit [DecidableEq D] in
theorem energy_pos (X : Kernel D) : 0 ≤ energy X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq D] in
theorem Balanced.lower [Nonempty D] (h : Balanced P) : 1 ≤ energy P := by
  let n : ℝ := Fintype.card D
  have hn : 0 < n := by unfold n; exact_mod_cast (Fintype.card_pos (α:=D))
  have grow := sum_le_sum (s := (univ : Finset D)) (f := fun _ => (1:ℝ))
    (g := fun i => n * ∑ j, (P i j)^2) (by
      intro i _
      dsimp only
      have bound := sum_le_sum (s := (univ : Finset D))
        (f := fun j => 2 * P i j)
        (g := fun j => n * (P i j)^2 + 1/n) (by
          intro j _
          dsimp only
          apply le_of_mul_le_mul_left _ hn
          rw [mul_add,mul_one_div_cancel hn.ne']
          nlinarith [sq_nonneg (n * P i j - 1)])
      rw [← mul_sum,h.rows,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at bound
      change 2*1 ≤ _ + n * (1/n) at bound
      rw [mul_one_div_cancel hn.ne'] at bound
      linarith)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at grow
  exact le_of_mul_le_mul_left grow hn

omit [DecidableEq D] in
theorem contract_vec (h : Balanced P) (f : D → ℝ) :
    ∑ j, (∑ i, f i * P i j)^2 ≤ ∑ i, (f i)^2 := by
  calc
    _ ≤ ∑ j, ∑ i, (f i)^2 * P i j := by
      apply sum_le_sum
      intro j _
      let m := ∑ i, f i * P i j
      have hh := sum_le_sum (s := (univ : Finset D))
        (f := fun i => 2*m*(f i * P i j))
        (g := fun i => (f i)^2 * P i j + m^2 * P i j) (by
          intro i _
          dsimp only
          nlinarith [mul_nonneg (sq_nonneg (f i-m)) (h.pos i j)])
      rw [← mul_sum,sum_add_distrib,← mul_sum,h.cols] at hh
      change 2*m*m ≤ _ at hh
      change m^2 ≤ _
      linarith
    _ = _ := by rw [sum_comm]; simp only [← mul_sum,h.rows,mul_one]

omit [DecidableEq D] in
theorem contract_right (h : Balanced P) (X : Kernel D) :
    energy (X * P) ≤ energy X := by
  unfold energy
  simp only [Matrix.mul_apply]
  exact sum_le_sum fun i _ => contract_vec h (X i)

omit [DecidableEq D] in
theorem contract_left (h : Balanced P) (X : Kernel D) :
    energy (P * X) ≤ energy X := by
  simpa only [← transpose_mul,energy_flip] using contract_right h.flip Xᵀ

omit [DecidableEq D] in
theorem trace_bound (X Y : Kernel D) :
    2 * (X * Y).trace ≤ energy X + energy Y := by
  rw [← energy_flip Y]
  simp only [trace,diag_apply,energy,transpose_apply,Matrix.mul_apply,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith [sq_nonneg (X i j - Y j i)]

omit [DecidableEq D] in
theorem diff_energy (X Y : Kernel D) : energy (X-Y) =
    energy X + energy Y - 2 * (Xᵀ * Y).trace := by
  rw [trace_mul_comm]
  simp only [energy,sub_apply,trace,diag_apply,Matrix.mul_apply,transpose_apply,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/- Drop in energy as a weighted sum of squared row differences. -/
omit [DecidableEq D] in
theorem variation (h : Balanced P) (X : Kernel D) :
    (∑ i, ∑ j, (Pᵀ * P) i j * ∑ k, (X i k - X j k)^2) =
      2 * (energy X - energy (P * X)) := by
  let A := Pᵀ * P
  have g : Balanced A := h.flip.comp h
  have cross : ∑ i, ∑ j, A i j * (∑ k, X i k * X j k) = energy (P * X) := by
    have eq : energy (P * X) = ((P*X)ᵀ * (P*X)).trace := by
      rw [trace_mul_comm]
      simp only [energy,trace,diag_apply,Matrix.mul_apply,transpose_apply,pow_two]
    rw [eq,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᵀ P X]
    rw [trace_mul_comm,Matrix.mul_assoc]
    simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,A]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    congr 1
    exact sum_congr rfl fun k _ => mul_comm _ _
  have f1 : ∑ i, ∑ j, A i j * ∑ k, (X i k)^2 = energy X := by
    simp only [← sum_mul,g.rows,one_mul,energy]
  have f2 : ∑ i, ∑ j, A i j * ∑ k, (X j k)^2 = energy X := by
    rw [sum_comm]
    simp only [← sum_mul,g.cols,one_mul,energy]
  have pieces (i j : D) : A i j * (∑ k, (X i k-X j k)^2) =
      A i j * (∑ k, X i k ^ 2) + A i j * (∑ k, X j k ^ 2) -
      2 * (A i j * (∑ k, X i k * X j k)) := by
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change (∑ i, ∑ j, A i j * ∑ k, (X i k-X j k)^2) = _
  simp_rw [pieces]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [f1,f2,cross]
  ring


structure Flow (P : Kernel D) where
  rev : D ≃ D
  inv : ∀ i, rev (rev i) = i
  back : ∀ i j, P (rev i) (rev j) = P j i
  pos : ∀ i j, 0 ≤ P i j
  contract : ∀ X : Kernel D, energy (X*P) ≤ energy X
  drop : ∀ X : Kernel D, energy (X*P) - energy (P*(X*P)) ≤ energy X - energy (P*X)
  near : ∀ X : Kernel D, energy (Matrix.of (fun i j => X (rev i) j) - P*X) ≤
    3 * (energy X - energy (P*X))

theorem Flow.power_pos (h : Flow P) (n : ℕ) (i j : D) : 0 ≤ (P^n) i j := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih k) (h.pos k j)


structure Turn (P : Kernel D) where
  rev : D ≃ D
  inv : ∀ i, rev (rev i) = i
  back : ∀ i j, P (rev i) (rev j) = P j i
  stoch : Balanced P
  shared : ∀ i j, P (rev i) j ≤ 2 * (Pᵀ * P) i j

def flipRows (r : D ≃ D) (X : Kernel D) : Kernel D := Matrix.of fun i j => X (r i) j

omit [DecidableEq D] in
theorem energy_rev (r : D ≃ D) (X : Kernel D) : energy (flipRows r X) = energy X :=
  r.sum_comp (fun i => ∑ j, (X i j)^2)

omit [DecidableEq D] in
theorem Turn.complement (h : Turn P) :
    Balanced (Pᵀ * P + Pᵀ * P - flipRows h.rev P) := by
  have g := h.stoch.flip.comp h.stoch
  constructor
  · intro i j
    simp only [sub_apply,add_apply,flipRows,of_apply]
    linarith [h.shared i j]
  · intro i
    simp only [sub_apply,add_apply,flipRows,of_apply,sum_sub_distrib,sum_add_distrib,g.rows,
      h.stoch.rows]
    norm_num
  · intro j
    simp only [sub_apply,add_apply,flipRows,of_apply,sum_sub_distrib,sum_add_distrib,g.cols]
    rw [h.rev.sum_comp (fun i => P i j),h.stoch.cols]
    norm_num

theorem Flow.reverse_power (h : Flow P) (n : ℕ) (i j : D) :
    (P^n) (h.rev i) (h.rev j) = (P^n) j i := by
  induction n generalizing i j with
  | zero => simp [Matrix.one_apply,eq_comm]
  | succ n ih =>
    conv_lhs => rw [pow_succ',Matrix.mul_apply]
    conv_rhs => rw [pow_succ,Matrix.mul_apply]
    rw [← h.rev.sum_comp (fun k => P (h.rev i) k * (P^n) k (h.rev j))]
    exact sum_congr rfl fun k _ => by rw [h.back,ih,mul_comm]

omit [DecidableEq D] in
theorem symmetry_bound (X Y : Kernel D) (hy : Yᵀ = Y) :
    energy X - (X*X).trace ≤ 2 * energy (Y-X) := by
  have h : energy X + energy Xᵀ - 2 * (X*X).trace ≤
      2 * (energy (Y-X) + energy (Y-X)ᵀ) := by
    rw [transpose_sub,hy]
    simp only [energy,sub_apply,trace,diag_apply,transpose_apply,Matrix.mul_apply,
      mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    nlinarith [sq_nonneg (X i j + X j i - 2 * Y i j)]
  rw [energy_flip,energy_flip] at h
  linarith

omit [DecidableEq D] in
theorem inner_self (X : Kernel D) : (Xᵀ * X).trace = energy X := by
  rw [trace_mul_comm]
  simp only [energy,trace,diag_apply,Matrix.mul_apply,transpose_apply,pow_two]

omit [DecidableEq D] in
theorem Turn.distance (h : Turn P) (X : Kernel D) :
    energy (flipRows h.rev X - P*X) ≤ 3 * (energy X - energy (P*X)) := by
  let B := flipRows h.rev P
  let H := Pᵀ * P + Pᵀ * P - B
  have h1 := trace_bound Xᵀ (H * X)
  rw [energy_flip] at h1
  have h2 : energy (H*X) ≤ energy X := contract_left h.complement X
  have h3 : (Xᵀ * (H * X)).trace ≤ energy X := by linarith
  have h4 : (Xᵀ * (Pᵀ * P * X)).trace = energy (P*X) := by
    rw [Matrix.mul_assoc Pᵀ,← Matrix.mul_assoc,← transpose_mul,inner_self]
  unfold H at h3
  rw [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,trace_sub,trace_add,h4] at h3
  have h5 : flipRows h.rev (flipRows h.rev X - P*X) = X - B * X := by
    ext i j
    simp [B,flipRows,h.inv,Matrix.mul_apply]
  have h6 : energy (B * X) = energy (P * X) := energy_rev h.rev (P * X)
  rw [← energy_rev h.rev (flipRows h.rev X - P*X),h5,diff_energy,h6]
  linarith

theorem Flow.trace_lower (h : Flow P) (n : ℕ) :
    energy (P^n) - 7 * (energy (P^n) - energy (P^(n+1))) ≤
      (P^((n+1)+(n+1))).trace := by
  have sym : (flipRows h.rev (P^n))ᵀ = flipRows h.rev (P^n) := by
    ext i j
    simpa only [transpose_apply,flipRows,of_apply,h.inv] using h.reverse_power n j (h.rev i)
  rw [pow_add P (n+1) (n+1),pow_succ' P n]
  linarith [symmetry_bound (P * P^n) _ sym,show energy (flipRows h.rev (P^n) - P*P^n) ≤ 3 * (energy (P^n) - energy (P * P^n)) from h.near (P^n)]


theorem Flow.decay (h : Flow P) : Antitone (fun n : ℕ => energy (P^n)) := by
  apply antitone_nat_of_succ_le
  intro n
  simpa only [pow_succ] using h.contract (P^n)

theorem Flow.loss (h : Flow P) :
    Antitone (fun n : ℕ => energy (P^n) - energy (P^(n+1))) := by
  apply antitone_nat_of_succ_le
  intro n
  have hh := h.drop (P^n)
  rw [← pow_succ,← pow_succ',← pow_succ'] at hh
  exact hh

theorem Flow.telescope (h : Flow P) (a b : ℕ) :
    b * (energy (P^(a+b)) - energy (P^(a+b+1))) ≤ energy (P^a) := by
  have hh := sum_le_sum (s := range b)
    (f := fun _ => energy (P^(a+b)) - energy (P^(a+b+1)))
    (g := fun j => energy (P^(a+j)) - energy (P^(a+(j+1)))) (by
      intro j hj
      rw [mem_range] at hj
      simpa only [← Nat.add_assoc] using h.loss (show a+j ≤ a+b by omega))
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub' (fun j => energy (P^(a+j))),
    Nat.add_zero] at hh
  simp only [Nat.add_zero] at hh
  linarith [energy_pos (P^(a+b))]

theorem Flow.mixed_trace (h : Flow P) (q : Balanced Q) {a n : ℕ}
    (hn : a+a ≤ n) : (Q * P^n).trace ≤ energy (P^a) := by
  rw [show n = a + (n-a) by omega,pow_add,← Matrix.mul_assoc]
  have hh : energy (P^(n-a)) ≤ energy (P^a) := h.decay (by omega)
  linarith [trace_bound (Q * P^a) (P^(n-a)),contract_left q (P^a)]

end
end Erdos64.Walks
