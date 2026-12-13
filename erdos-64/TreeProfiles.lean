import TreePolynomials

/-!
# Positive mixtures, a cut in a walk, and the two scales
-/
namespace Erdos64.Tree
open Finset
noncomputable section

inductive Geo : (ℕ → ℝ) → Prop
  | point (a b : ℝ) (ha : 0 ≤ a) (hb : 3/4 ≤ b) : Geo (fun n => a*b^n)
  | plus {f g} : Geo f → Geo g → Geo (fun i => f i + g i)

variable {f g : ℕ → ℝ}

theorem Geo.nonneg (hf : Geo f) (n : ℕ) : 0 ≤ f n := by
  induction hf with
  | point a b ha hb => exact mul_nonneg ha (pow_nonneg (by linarith) n)
  | plus _ _ ih jh => exact add_nonneg ih jh

theorem Geo.sum {I : Type*} (w : I → ℕ → ℝ) (s : Finset I) (h : ∀ i, Geo (w i)) :
    Geo (fun n => ∑ i ∈ s, w i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Geo.point 0 1 le_rfl (by norm_num)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact Geo.plus (h i) ih

theorem Geo.shift (hf : Geo f) (n : ℕ) : 9 * f n ≤ 16 * f (n+2) := by
  induction hf with
  | point a b ha hb =>
    dsimp only
    rw [pow_add]
    have hn : 0 ≤ a*b^n := mul_nonneg ha (pow_nonneg (by linarith) n)
    have h2 : (9:ℝ) ≤ 16*b^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h2 hn]
  | plus _ _ ih jh => dsimp only; linarith

theorem Geo.interp {u : ℝ} (hf : Geo f) (d : 0 ≤ u) (p q : ℕ) :
    f p * u^q ≤ f (p+q) + f 0 * u^(p+q) := by
  induction hf with
  | point a b ha hb =>
    dsimp only
    rw [pow_zero,mul_one,pow_add,pow_add]
    have h0 : 0 ≤ b := by linarith
    rcases le_total b u with he|he
    · have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 he p)
        (mul_nonneg ha (pow_nonneg d q))
      have h2 := mul_nonneg ha (mul_nonneg (pow_nonneg h0 p) (pow_nonneg h0 q))
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d he q)
        (mul_nonneg ha (pow_nonneg h0 p))
      have h2 := mul_nonneg ha (mul_nonneg (pow_nonneg d p) (pow_nonneg d q))
      linarith
  | plus _ _ ih jh => dsimp only; linarith

theorem Geo.product (hf : Geo f) (hg : Geo g) (k p q : ℕ) :
    f (k+p)*g (k+q) ≤ f k*g (k+(p+q)) + f (k+(p+q))*g k := by
  induction hf with
  | plus _ _ ih jh => dsimp only; linarith
  | point a b ha hb =>
    induction hg with
    | plus _ _ ih jh => dsimp only at ih jh ⊢; linarith
    | point c d hc hd =>
      dsimp only
      simp only [pow_add]
      have h0 : 0 ≤ b := by linarith
      have h1 : 0 ≤ d := by linarith
      rcases le_total b d with h|h
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h p)
          (by positivity : 0 ≤ a*c*b^k*d^k*d^q)]
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h q)
          (by positivity : 0 ≤ a*c*b^k*d^k*b^p)]

def Profile (L : ℕ) (r : ℕ → ℝ) (mass : ℝ) (H : ℕ → ℝ) : Prop :=
  Geo H ∧ H 0 ≤ 45 ∧ mass ≤ H L ∧ (∀ n ≤ L, r n ≤ H n) ∧
  (∀ n, 2*n ≤ L → H (2*n) ≤ r (2*n) + 80*eta^(2*n))

/-- The finite measure has a distinguished constant contribution.
The remaining weights and nodes encode the centered indicator. -/
def Moments (L : ℕ) (r : ℕ → ℝ) (mass : ℝ) : Prop :=
  0 ≤ mass ∧ mass ≤ 1 ∧ ∃ (N : ℕ) (w z : Fin N → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1 ∧
    ∀ n ≤ L, r n = mass + ∑ i, w i * Q (z i) n

theorem profile {L : ℕ} {r : ℕ → ℝ} {mass : ℝ} (h : Moments L r mass) :
    ∃ H, Profile L r mass H := by
  classical
  obtain ⟨hm,hm',N,w,z,hw,hw',eq⟩ := h
  choose a b ha ha' hb h1 h2 using fun i => atom (z i)
  let F (i : Fin N) (n : ℕ) := w i * a i * (b i)^n
  let S (n : ℕ) := ∑ i, F i n
  have hs : Geo S := Geo.sum F univ (fun i => Geo.point _ _ (mul_nonneg (hw i) (ha i)) (hb i))
  have hm0 : Geo (fun _ => mass) := by simpa using Geo.point mass 1 hm (by norm_num)
  have he : Geo (fun n => 40*eta^n) := Geo.point _ _ (by norm_num) (by norm_num [eta])
  refine ⟨fun n => mass + S n + 40*eta^n, (hm0.plus hs).plus he,?_,?_,?_,?_⟩
  · have hh : S 0 ≤ ∑ i, w i * 4 := by
      exact sum_le_sum fun i _ => by
        simpa [F] using mul_le_mul_of_nonneg_left (ha' i) (hw i)
    rw [← sum_mul] at hh
    dsimp only
    rw [pow_zero]
    linarith
  · have := hs.nonneg L
    have hp := pow_nonneg eta_pos.le L
    dsimp only
    linarith
  · intro n hn
    have hi : ∑ i, w i * Q (z i) n ≤ ∑ i, (F i n + w i * (40*eta^n)) := by
      apply sum_le_sum
      intro i _
      unfold F
      linarith [mul_le_mul_of_nonneg_left (h1 i n) (hw i)]
    rw [sum_add_distrib,← sum_mul] at hi
    change _ ≤ S n + _ at hi
    dsimp only
    rw [eq n hn]
    linarith [mul_le_mul_of_nonneg_right hw'
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 40) (pow_nonneg eta_pos.le n))]
  · intro n hn
    have hi : S (2*n) ≤ ∑ i, (w i * Q (z i) (2*n) + w i * (40*eta^(2*n))) := by
      apply sum_le_sum
      intro i _
      unfold F
      linarith [mul_le_mul_of_nonneg_left (h2 i n) (hw i)]
    rw [sum_add_distrib,← sum_mul] at hi
    dsimp only
    rw [eq _ hn]
    linarith [mul_le_mul_of_nonneg_right hw'
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 40) (pow_nonneg eta_pos.le (2*n)))]


theorem seam {L : ℕ} {R : ℕ → ℕ → ℝ} (hf : Geo f)
    (left : ∀ i ≤ L, R 0 i ≤ f i) (right : ∀ i ≤ L, R i 0 ≤ f i)
    (cut : ∀ i j, i+j+2 ≤ L → R (i+1) (j+1) ≤ f (i+j+2) + R i j / 2)
    (i j : ℕ) (hl : i+j ≤ L) : R i j ≤ 9 * f (i+j) := by
  induction i generalizing j with
  | zero =>
    rw [zero_add] at hl ⊢
    linarith [left _ hl,hf.nonneg j]
  | succ i ih =>
    cases j with
    | zero =>
      rw [add_zero] at hl ⊢
      linarith [right _ hl,hf.nonneg (i+1)]
    | succ j =>
      rw [show i+1+(j+1) = i+j+2 by omega] at hl ⊢
      linarith [cut _ _ hl,ih j (by omega),hf.shift (i+j)]

theorem grow {M u : ℝ} (hu : 0 < u) (hf : Geo f) (z : f 0 ≤ 45) (p q : ℕ)
    (h : f (p+q) ≤ M) (small : 4096 * u^(p+q) ≤ M) :
    f p * u^q ≤ 81/80 * M := by
  have hn := pow_nonneg hu.le (p+q)
  linarith [hf.interp hu.le p q,mul_le_mul_of_nonneg_right z hn]

theorem pair {L d t : ℕ} {M u : ℝ} (hu : 0 < u) (hf : Geo f) (hg : Geo g)
    (zf : f 0 ≤ 45) (zg : g 0 ≤ 45)
    (sf : f t ≤ 80*eta^t) (sg : g t ≤ 80*eta^t)
    (lf : f L ≤ M) (lg : g L ≤ M) (small : 4096 * u^L ≤ M)
    (lo : t ≤ d) (hi : d+t ≤ L) :
    (f d * g (L-d)) * u^t ≤ 162 * eta^t * M := by
  have prod := hf.product hg t (d-t) (L-d-t)
  rw [show t+(d-t) = d by omega,show t+(L-d-t) = L-d by omega,
    show t+(d-t+(L-d-t)) = L-t by omega] at prod
  have h1 : f (L-t) * u^t ≤ 81/80 * M :=
    grow hu hf zf _ _ (by rwa [Nat.sub_add_cancel (by omega)]) (by rwa [Nat.sub_add_cancel (by omega)])
  have h2 : g (L-t) * u^t ≤ 81/80 * M :=
    grow hu hg zg _ _ (by rwa [Nat.sub_add_cancel (by omega)]) (by rwa [Nat.sub_add_cancel (by omega)])
  have hp := pow_nonneg hu.le t
  have he := mul_nonneg (by norm_num : (0:ℝ) ≤ 80) (pow_nonneg eta_pos.le t)
  linarith [mul_le_mul_of_nonneg_right prod hp,
    mul_le_mul sf h2 (mul_nonneg (hg.nonneg _) hp) he,
    mul_le_mul sg h1 (mul_nonneg (hf.nonneg _) hp) he]

theorem gap_scale (k : ℕ) :
    65536 * ((2^k : ℕ) : ℝ)^2 * eta^(6*k+48) ≤ delta^(6*k+48) := by
  have h : 2 * eta^3 ≤ delta^3 := by norm_num [eta,delta]
  have p := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (pow_nonneg eta_pos.le 3)) h (k*2+16)
  rw [mul_pow,← pow_mul,← pow_mul,pow_add (2:ℝ) (k*2) 16,pow_mul (2:ℝ) k 2,
    show 3*(k*2+16) = 6*k+48 by omega] at p
  rw [Nat.cast_pow,Nat.cast_ofNat]
  linarith

theorem size_scale {m L n : ℕ} (size : n ≤ 2^m) (len : 36*(m+12) ≤ L) :
    4096 * delta^L * (n:ℝ) ≤ 1 := by
  have hd : 2*delta^36 ≤ 1 := by norm_num [delta]
  have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (pow_nonneg delta_pos.le 36)) hd (m+12)
  rw [mul_pow,← pow_mul,pow_add (2:ℝ) m 12,one_pow] at h1
  have h2 : (n:ℝ) ≤ 2^m := by exact_mod_cast size
  have h3 := pow_le_pow_of_le_one delta_pos.le (by norm_num [delta] : delta ≤ 1) len
  linarith [mul_le_mul h3 h2 (Nat.cast_nonneg n) (pow_nonneg delta_pos.le (36*(m+12)))]

end
end Erdos64.Tree
