import TreePolynomials

/-!
# Numerical induction for joining simple paths

This file checks the scale choices and the two error estimates from the written proof.
The block transition construction and the graph estimates remain on paper.
-/
namespace Erdos64.Blocks
noncomputable section

def jump (a d : ℕ) := 14 + (a+d-9)/10
def target (a d : ℕ) := 5*a+4*d+65
def allowance (a : ℕ) : ℝ := ((2:ℝ)^(a+16))⁻¹

theorem dyadic_lower (j : ℕ) : 1+j ≤ 2^j := by
  induction j with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem budget {a d p : ℕ} (ha : 7 ≤ a) (hd : 2 ≤ d)
    (mode : (112+8*d ≤ 2^a ∧ p = 2^a-1) ∨ (21 ≤ a ∧ p = target a d) ∨
      (a = 9 ∧ d = 2 ∧ p = 160) ∨ (a = 10 ∧ d = 3 ∧ p = 256)) :
    let b := jump a d
    let L := a+b
    let t := target L d + 21+3*d
    4*a+2*b+d+40 ≤ p ∧ 2*L+t ≤ 2*p ∧ 36*t ≤ 2^b := by
  have hx : 128*(a-6) ≤ 2^a := by
    have hh := Nat.mul_le_mul_left 128 (dyadic_lower (a-7))
    rw [show 1+(a-7) = a-6 by omega,show 128 = 2^7 from rfl,← pow_add,
      show 7+(a-7) = a by omega] at hh
    exact hh
  have big : 16384*(1+(a+d-9)/10) ≤ 2^(jump a d) := by
    rw [jump,pow_add]
    exact Nat.mul_le_mul_left 16384 (dyadic_lower _)
  simp only [jump,target] at *
  omega

theorem estimates :
    (1.51:ℝ)^2*1.06*0.34 + 1.01/8 < 0.98 ∧
    1+106/10000 ≤ (1.06:ℝ)*0.98^2 ∧
    4*(1.51:ℝ)^4*2^2 ≤ 100 ∧ 4*(1.51:ℝ)^2*2 ≤ 64 ∧
    (2:ℝ)*0.98^36 ≤ 1 ∧
    (2:ℝ)*((2:ℝ)^22)⁻¹ < 1/100000 := by norm_num

theorem doubling {u : ℝ} (hu : 0 ≤ u) (h : 2*u^36 ≤ 1)
    {t s : ℕ} (he : 36*t ≤ s) (h1 : u ≤ 1) : u^s ≤ ((2:ℝ)^t)⁻¹ := by
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*u^36) h t
  rw [mul_pow,← pow_mul,one_pow,mul_comm] at hh
  apply le_trans (pow_le_pow_of_le_one hu h1 he)
  rw [← one_div,le_div_iff₀ (by positivity)]
  exact hh

theorem lower_scale {p a t : ℕ} {m : ℝ} (hm : m ≤ ((2:ℝ)^p)⁻¹)
    (le : a+t ≤ p) : 2^a*m ≤ ((2:ℝ)^t)⁻¹ := by
  refine le_trans (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) le

/-- Assuming the two estimates on the proposal law in PathBlocks.md,
the discarded mass fits the allowance, and the next endpoint bound follows. -/
theorem step {a d p : ℕ} (ha : 7 ≤ a) (hd : 2 ≤ d)
    (mode : (112+8*d ≤ 2^a ∧ p = 2^a-1) ∨ (21 ≤ a ∧ p = target a d) ∨
      (a = 9 ∧ d = 2 ∧ p = 160) ∨ (a = 10 ∧ d = 3 ∧ p = 256))
    {m : ℝ} (hm : m ≤ ((2:ℝ)^p)⁻¹) (pos : 0 ≤ m) :
    let b := jump a d
    let L := a+b
    let R := (2:ℝ)^L
    2^8*2^d*R^2*m / allowance a ≤ allowance a ∧
    2^(20+3*d)*((0.98:ℝ)^(2^b : ℕ)+R^2*m^2) ≤ ((2:ℝ)^(target L d))⁻¹ := by
  obtain ⟨le1,le2,le3⟩ := budget ha hd mode
  dsimp only
  constructor
  · rw [allowance,div_le_iff₀ (by positivity),← pow_mul,← pow_add,← pow_add,
      ← mul_inv,← pow_add]
    apply lower_scale hm
    omega
  · let L := a+jump a d
    let t := target L d+21+3*d
    have h1 : (0.98:ℝ)^(2^(jump a d) : ℕ) ≤ ((2:ℝ)^t)⁻¹ :=
      doubling (by norm_num) (by norm_num) le3 (by norm_num)
    have h2 : ((2:ℝ)^L)^2 * m^2 ≤ ((2:ℝ)^t)⁻¹ := by
      have hh := pow_le_pow_left₀ pos hm 2
      rw [inv_pow,← pow_mul] at hh
      rw [← pow_mul]
      apply lower_scale hh
      unfold t L
      omega
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)) ?_
    rw [← two_mul,← mul_assoc,← pow_succ]
    apply lower_scale (le_refl _)
    unfold t L
    omega

/-- Distances multiplied by four to avoid fractions. A positive overlap of the two
cells gives strict inequalities at both ends of the interval. -/
theorem triangle_lift {n h e : ℕ} (ends : e ≤ 2) (inside : 200 ≤ n-1 → 4 ≤ h)
    (lo : 2048 < 4*n + 6*h + 6*e + 4)
    (hi : 4*n + 6*h < 2052) (cap : h+1 ≤ n) :
    204 ≤ n ∧ n ≤ 512 ∧ ∃ j ≤ h, n+h+e+j = 512 := by
  have hn : 204 ≤ n := by omega
  have hh := inside (by omega)
  exact ⟨hn,by omega,512-(n+h+e),by omega,by omega⟩

end
end Erdos64.Blocks

#print axioms Erdos64.Blocks.budget
#print axioms Erdos64.Blocks.estimates
#print axioms Erdos64.Blocks.step
#print axioms Erdos64.Blocks.triangle_lift
