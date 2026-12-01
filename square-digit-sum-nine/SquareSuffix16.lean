import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

namespace SquareSuffix16

/-- If the high digit position is even and the lower position is at most
half as high, the candidate lies strictly between explicit consecutive squares. -/
theorem separated_even (n a b : ℕ) (hn : 375501 < n) (hb : b ≤ a) :
    n^2 ≠ 100 * (10^(2*a) + 10^b) + 16 := by
  intro he
  have ha : 1 ≤ a := by
    by_contra! h
    have ea : a = 0 := by omega
    have eb : b = 0 := by omega
    rw [ea, eb] at he
    norm_num at he
    nlinarith
  let c : ℕ := 10^a
  have hc : 10 ≤ c := by
    change 10^1 ≤ 10^a
    exact Nat.pow_le_pow_right (by decide) ha
  have hpow : 10^(2*a) = c^2 := by rw [two_mul, pow_add]; dsimp [c]; ring
  rw [hpow] at he
  rcases lt_or_eq_of_le hb with h | rfl
  · have hd : 10^b * 10 ≤ c := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < (10:ℕ)^b := Nat.pow_pos (by decide)
    have low : (10*c)^2 < n^2 := by nlinarith
    have high : n^2 < (10*c+1)^2 := by nlinarith
    have h1 : 10*c < n := by
      by_contra! e
      have hh := Nat.mul_le_mul e e
      nlinarith
    have h2 : n < 10*c+1 := by
      by_contra! e
      have hh := Nat.mul_le_mul e e
      nlinarith
    omega
  · change n^2 = 100 * (c^2 + c) + 16 at he
    have low : (10*c+4)^2 < n^2 := by nlinarith
    have high : n^2 < (10*c+5)^2 := by nlinarith
    have h1 : 10*c+4 < n := by
      by_contra! e
      have hh := Nat.mul_le_mul e e
      nlinarith
    have h2 : n < 10*c+5 := by
      by_contra! e
      have hh := Nat.mul_le_mul e e
      nlinarith
    omega

/-- The factor difference is eight, so the complete power of five
must go into just one of the two neighboring factors. -/
theorem five_power_bound {n a b : ℕ} (hn : 4 < n) (hb : b ≤ a)
    (he : n^2 = 100 * (10^a + 10^b) + 16) : 5^(b+2) ≤ n+4 := by
  let d : ℕ := a-b
  have ha : a = b+d := by dsimp [d]; omega
  have hf : (n-4)*(n+4) = 100 * (10^a + 10^b) := by
    have hc : n - 4 + 4 = n := by omega
    nlinarith
  have hdiv : 5^(b+2) ∣ (n - 4)*(n+4) := by
    refine ⟨4 * 2^b * (10^d + 1), ?_⟩
    rw [hf, ha, pow_add, pow_add]
    have hpow : (10:ℕ)^b = 2^b * 5^b := by rw [← mul_pow]; norm_num
    rw [hpow]
    ring
  have hp : Nat.Prime 5 := by decide
  by_cases h : 5 ∣ n-4
  · have hnot : ¬ 5 ∣ n+4 := by
      intro hh
      obtain ⟨u,hu⟩ := h
      obtain ⟨v,hv⟩ := hh
      omega
    have hcop := (hp.coprime_iff_not_dvd.mpr hnot).pow_left (b+2)
    exact (Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdiv)).trans (by omega)
  · have hcop := (hp.coprime_iff_not_dvd.mpr h).pow_left (b+2)
    exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdiv)

/-- With both positions equal the five-adic bound alone contradicts the equation. -/
theorem diagonal {n a : ℕ} (hn : 4 < n) :
    n^2 ≠ 100 * (10^a + 10^a) + 16 := by
  intro he
  have hh := five_power_bound hn (le_refl a) he
  rw [pow_add] at hh
  norm_num at hh
  have hp : 1 ≤ (5:ℕ)^a := Nat.pow_pos (by decide)
  have hlo : 21 * 5^a ≤ n := by omega
  have hs := Nat.mul_le_mul hlo hlo
  have hf : (21 * (5:ℕ)^a) * (21 * 5^a) = 441 * 25^a := by
    calc
      _ = 441 * (5^a * 5^a) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  rw [hf] at hs
  have hle : (10:ℕ)^a ≤ 25^a := Nat.pow_le_pow_left (by decide) _
  have hx : 1 ≤ (10:ℕ)^a := Nat.pow_pos (by decide)
  nlinarith

private theorem pow_period37 (a : ℕ) : (10:ℕ)^a % 37 = 10^(a%3) % 37 := by
  have hp : Nat.ModEq 37 (10^3) 1 := by decide
  have hh : Nat.ModEq 37 ((10^3)^(a/3)) (1^(a/3)) := hp.pow _
  have hx := (Nat.ModEq.refl ((10:ℕ)^(a%3))).mul hh
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hx
  exact hx

private theorem mod37_certificate :
    ∀ x : Fin 37, ∀ a b : Fin 3,
      x.val^2 % 37 = (100 * (10^a.val + 10^b.val) + 16) % 37 →
        (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 2) := by
  decide

/-- Exact obstruction modulo 37. In particular neither digit position
can be divisible by 3. -/
theorem exponent_mod37 {n a b : ℕ}
    (h : n^2 = 100 * (10^a + 10^b) + 16) :
    (a%3 = 1 ∧ b%3 = 2) ∨ (a%3 = 2 ∧ b%3 = 1) ∨ (a%3 = 2 ∧ b%3 = 2) := by
  apply mod37_certificate ⟨n % 37, by omega⟩ ⟨a % 3, by omega⟩ ⟨b % 3, by omega⟩
  change Nat.ModEq 37 ((n%37)^2) (100*(10^(a%3)+10^(b%3))+16)
  have ha : Nat.ModEq 37 (10^a) (10^(a%3)) := pow_period37 a
  have hb : Nat.ModEq 37 (10^b) (10^(b%3)) := pow_period37 b
  have hn : Nat.ModEq 37 (n%37) n := by simp [Nat.ModEq]
  apply (hn.pow 2).trans
  rw [h]
  exact ((Nat.ModEq.refl 100).mul (ha.add hb)).add (Nat.ModEq.refl 16)

/-- A square with suffix 16 cannot have its two nonzero positions close
together. This uniform bound does not require the larger exponent to be even. -/
theorem exponent_separation {n a b : ℕ} (hn : 4 < n) (hb : b ≤ a)
    (he : n^2 = 100 * (10^a + 10^b) + 16) : b + b/3 < a := by
  have hh := five_power_bound hn hb he
  rw [pow_add] at hh
  norm_num at hh
  have hp : 1 ≤ (5:ℕ)^b := Nat.pow_pos (by decide)
  have hlo : 21 * 5^b ≤ n := by omega
  have hs := Nat.mul_le_mul hlo hlo
  have hf : (21 * (5:ℕ)^b) * (21 * 5^b) = 441 * 25^b := by
    calc
      _ = 441 * (5^b * 5^b) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  rw [hf] at hs
  have hbb : (10:ℕ)^b ≤ 10^a := Nat.pow_le_pow_right (by decide) hb
  have hpos : 1 ≤ (10:ℕ)^a := Nat.pow_pos (by decide)
  have haux : (10:ℕ)^(b+b/3) ≤ 25^b := by
    set q := b/3
    set r := b%3
    have hbr : b = 3*q+r := by dsimp [q,r]; omega
    have heq : b+q = 4*q+r := by omega
    rw [heq, hbr]
    simp only [pow_add, pow_mul]
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide : (10:ℕ)^4 ≤ 25^3) q)
      (Nat.pow_le_pow_left (by decide : (10:ℕ) ≤ 25) r)
  contrapose! haux
  have hle : (10:ℕ)^a ≤ 10^(b+b/3) := Nat.pow_le_pow_right (by decide) haux
  nlinarith

/-- No even high exponent is possible. The five-adic bound forces
the lower exponent below three quarters of the higher one; in the
remaining balanced range the two-term square-root approximation is
an integer and traps the candidate strictly between consecutive squares. -/
theorem high_even {n c b : ℕ} (hn : 375501 < n) (hb : b ≤ 2*c) :
    n^2 ≠ 100 * (10^(2*c) + 10^b) + 16 := by
  intro he
  by_cases hbc : b ≤ c
  · exact separated_even n c b hn hbc he
  have hh := exponent_separation (n := n) (a := 2*c) (b := b) (by omega) hb he
  let r := b-c
  have hr : 0 < r := by dsimp [r]; omega
  have hrc : 2*r < c := by dsimp [r]; omega
  have hcb : c+r = b := by dsimp [r]; omega
  let M : ℕ := 10*10^c
  let B : ℕ := 5*10^r
  have hM : M^2 = 100*10^(2*c) := by
    dsimp [M]
    rw [two_mul, pow_add]
    ring
  have hMB : 2*M*B = 100*10^b := by
    dsimp [M,B]
    rw [← hcb, pow_add]
    ring
  have hB : B^2 = 25*10^(2*r) := by
    dsimp [B]
    rw [two_mul, pow_add]
    ring
  have hrpow : (10:ℕ) ≤ 10^r := by
    change 10^1 ≤ 10^r
    exact Nat.pow_le_pow_right (by decide) hr
  have hbmin : 50 ≤ B := by dsimp [B]; omega
  have hcpos : 1 ≤ (10:ℕ)^c := Nat.pow_pos (by decide)
  have hgap : 10^(2*r)*10 ≤ (10:ℕ)^c := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hgap' : B^2 < 2*M := by
    dsimp [M]
    omega
  have he' : n^2 = M^2 + 2*M*B + 16 := by rw [he,hM,hMB]; ring
  let L := M+B-1
  have hL : L+1 = M+B := by dsimp [L]; omega
  have hlow : L^2 < n^2 := by nlinarith
  have hhigh : n^2 < (L+1)^2 := by rw [hL]; nlinarith
  have h1 : L < n := by
    by_contra! h
    have := Nat.mul_le_mul h h
    nlinarith
  have h2 : n < L+1 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    nlinarith
  omega

#print axioms separated_even
#print axioms five_power_bound
#print axioms diagonal
#print axioms exponent_mod37
#print axioms exponent_separation
#print axioms high_even
end SquareSuffix16
