import WalkEnergy

/-!
# Discarding walks that use forbidden darts
Deleted mass is never redistributed. The two energy estimates still hold.
-/
namespace Erdos64.Walks
open Finset Matrix
noncomputable section
variable {D : Type*} [Fintype D] [DecidableEq D] {P Q : Kernel D}
variable (A : D → Prop) [DecidablePred A]

def keep (X : Kernel D) : Kernel D := Matrix.of fun i j => if A i then X i j else 0
def cut (P : Kernel D) : Kernel D := Matrix.of fun i j => if A i ∧ A j then P i j else 0

omit [DecidableEq D] in
theorem cut_mul (P X : Kernel D) : cut A P * X = keep A (P * keep A X) := by
  ext i j
  by_cases hh : A i
  · simp [cut,keep,Matrix.mul_apply,hh,ite_mul,mul_ite]
  · simp [cut,keep,Matrix.mul_apply,hh]

omit [DecidableEq D] in
theorem keep_mul (X Y : Kernel D) : keep A (X * Y) = keep A X * Y := by
  ext i j
  by_cases hh : A i <;> simp [keep,Matrix.mul_apply,hh]

omit [DecidableEq D] in
theorem keep_diff (X : Kernel D) : energy X - energy (keep A X) = energy (X - keep A X) := by
  simp only [energy,sub_apply,keep,of_apply,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : A i <;> simp [hi]

omit [DecidableEq D] in
theorem keep_le (X : Kernel D) : energy (keep A X) ≤ energy X :=
  sub_nonneg.mp ((keep_diff A X).symm ▸ energy_pos _)

omit [DecidableEq D] in
theorem cut_vec (h : Balanced P) (f : D → ℝ) :
    ∑ j, (∑ i, f i * cut A P i j)^2 ≤ ∑ i, (f i)^2 := by
  let g := fun i => if A i then f i else 0
  calc
    _ ≤ ∑ j, (∑ i, g i * P i j)^2 := by
      apply sum_le_sum
      intro j _
      by_cases hj : A j
      · simp [g,cut,hj,ite_mul,mul_ite]
      · simp [cut,hj,sq_nonneg]
    _ ≤ ∑ i, (g i)^2 := contract_vec h g
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      by_cases hi : A i <;> simp [g,hi,sq_nonneg]

omit [DecidableEq D] in
theorem cut_contract (h : Balanced P) (X : Kernel D) :
    energy (X * cut A P) ≤ energy X := sum_le_sum fun i _ => cut_vec A h (X i)

omit [DecidableEq D] in
theorem drop_keep (h : Balanced P) (X : Kernel D) :
    energy (X*cut A P) - energy (keep A (X*cut A P)) ≤ energy X - energy (keep A X) := by
  rw [keep_diff,keep_diff,keep_mul,← Matrix.sub_mul]
  exact cut_contract A h _

omit [DecidableEq D] in
theorem drop_main (h : Balanced P) (X : Kernel D) :
    energy (X*cut A P) - energy (P*(X*cut A P)) ≤ energy X - energy (P*X) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← variation h,← variation h]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ ((h.flip.comp h).pos i j)
  simpa only [sub_mul,sum_sub_distrib,Matrix.mul_apply] using
    cut_vec A h (fun k => X i k-X j k)

omit [DecidableEq D] in
theorem drop_cut (h : Balanced P) (X : Kernel D) :
    energy (X*cut A P) - energy (cut A P*(X*cut A P)) ≤ energy X - energy (cut A P*X) := by
  have ha := drop_keep A h X
  have hb := drop_main A h (keep A X)
  have hc := drop_keep A h (P*keep A X)
  rw [cut_mul A P (X*cut A P),cut_mul A P X]
  simp only [keep_mul,Matrix.mul_assoc] at ha hb hc ⊢
  linarith

omit [DecidableEq D] in
theorem keep_distance (X Y : Kernel D) :
    energy (X - keep A Y) ≤ energy X - energy (keep A X) + energy (keep A X - Y) := by
  simp only [energy,sub_apply,keep,of_apply,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : A i
  · simp [hi]
  · simp only [hi,if_false,sub_zero,zero_sub,neg_sq]
    have hh := sum_nonneg (s := (univ : Finset D)) (fun j _ => sq_nonneg (Y i j))
    simp [sum_add_distrib,hh]

omit [DecidableEq D] in
theorem cut_distance (h : Turn P) (sym : ∀ i, A (h.rev i) ↔ A i) (X : Kernel D) :
    energy (flipRows h.rev X - cut A P*X) ≤ 3 * (energy X - energy (cut A P*X)) := by
  rw [cut_mul]
  have hh := keep_distance A (flipRows h.rev X) (P * keep A X)
  have eq : keep A (flipRows h.rev X) = flipRows h.rev (keep A X) := by
    ext i j
    simp [keep,flipRows,sym]
  rw [eq,energy_rev,energy_rev] at hh
  linarith [keep_le A X,keep_le A (P * keep A X),h.distance (keep A X)]

def cut_flow (h : Turn P) (sym : ∀ i, A (h.rev i) ↔ A i) : Flow (cut A P) where
  rev := h.rev
  inv := h.inv
  back := by
    intro i j
    simp [cut,sym,h.back,and_comm]
  pos := by
    intro i j
    simp only [cut,of_apply]
    split
    · exact h.stoch.pos i j
    · exact le_rfl
  contract := cut_contract A h.stoch
  drop := drop_cut A h.stoch
  near := cut_distance A h sym


def mass (X : Kernel D) : ℝ := ∑ i, ∑ j, X i j
def removed := (univ.filter (fun i => ¬ A i)).card

omit [DecidableEq D] in
theorem rows_left (h : Balanced P) (hq : ∀ i, ∑ j, Q i j ≤ 1) (i : D) :
    ∑ j, (P*Q) i j ≤ 1 := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← mul_sum]
  exact (sum_le_sum (fun j _ => mul_le_of_le_one_right (h.pos i j) (hq j))).trans (h.rows i).le

omit [DecidableEq D] in
theorem rows_keep (hq : ∀ i, ∑ j, Q i j ≤ 1) (i : D) : ∑ j, keep A Q i j ≤ 1 := by
  by_cases hi : A i
  · simpa only [keep,of_apply,hi,if_true] using hq i
  · simp [keep,hi]

theorem rows_power (h : Balanced P) (n : ℕ) (i : D) :
    ∑ j, (cut A P^n) i j ≤ 1 := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ',cut_mul]
    exact rows_keep A (rows_left h (rows_keep A ih)) i

omit [DecidableEq D] in
theorem mass_left (h : Balanced P) (X : Kernel D) : mass (P*X) = mass X := by
  simp only [mass,Matrix.mul_apply]
  simp_rw [sum_comm (s := univ) (t := univ) (f := fun j k => P _ k * X k j)]
  simp only [← mul_sum]
  rw [sum_comm]
  simp only [← sum_mul,h.cols,one_mul]

omit [DecidableEq D] in
theorem mass_keep (hq : ∀ i, ∑ j, Q i j ≤ 1) :
    mass Q - mass (keep A Q) ≤ removed A := by
  have eq : (removed A : ℝ) = ∑ i, (if ¬ A i then (1:ℝ) else 0) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [eq,mass,mass,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : A i
  · simp [keep,hi]
  · simpa [keep,hi] using hq i

theorem survive (h : Balanced P) (n : ℕ) :
    (Fintype.card D : ℝ) - 2 * removed A * n ≤ mass (cut A P^n) := by
  induction n with
  | zero => simp [mass,Matrix.one_apply]
  | succ n ih =>
    have hh := mass_keep A (rows_left h (rows_keep A (rows_power A h n)))
    rw [mass_left h] at hh
    rw [pow_succ',cut_mul,Nat.cast_succ]
    linarith [mass_keep A (rows_power A h n)]

omit [DecidableEq D] in
theorem quarter [Nonempty D] (X : Kernel D) (hm : (Fintype.card D : ℝ) ≤ 2 * mass X) :
    1 ≤ 4 * energy X := by
  let d : ℝ := Fintype.card D
  have hd : 0 < d := by unfold d; exact_mod_cast (Fintype.card_pos (α:=D))
  have hs : 4*d*mass X ≤ 4*d^2*energy X + d^2 := by
    have eq : d^2 = ∑ _i : D, ∑ _j : D, (1:ℝ) := by
      simp [d,pow_two]
    conv_rhs => rhs; rw [eq]
    simp only [mass,energy,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    nlinarith [sq_nonneg (2*d*X i j - 1)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  change d ≤ 2*mass X at hm
  nlinarith [mul_le_mul_of_nonneg_left hm hd.le]

theorem survive_energy [Nonempty D] (h : Balanced P) (n : ℕ)
    (small : 4 * removed A * n ≤ Fintype.card D) : 1 ≤ 4 * energy (cut A P^n) := by
  apply quarter
  have hs : (4:ℝ) * removed A * n ≤ Fintype.card D := by exact_mod_cast small
  linarith [survive A h n]

end
end Erdos64.Walks
