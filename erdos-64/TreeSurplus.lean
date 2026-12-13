import TreeProfiles

/-!
# A surplus over the repeated-vertex bound
Inputs are the finite spherical moment identities, the short return
exclusion, and the elementary two-segment inequalities. This module
proves the analytic implication. The graph interpretation of the inputs
and the union bound using the strict surplus are in TreeGraph and TreeCycles.
-/
namespace Erdos64.Tree
open Finset
noncomputable section

theorem crossing {L d t : ℕ} {M W u : ℝ} (hu : 0 < u) (hw : 0 < W) {r s f g : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hf : Geo f) (hg : Geo g)
    (zf : f 0 ≤ 45) (zg : g 0 ≤ 45)
    (sf : f t ≤ 80*eta^t) (sg : g t ≤ 80*eta^t)
    (lf : f L ≤ M) (lg : g L ≤ M) (small : 4096 * u^L ≤ M)
    (lo : t ≤ d) (hi : d+t ≤ L)
    (scale : W * (L:ℝ)^2 * eta^t ≤ u^t)
    (upper : ∀ i ≤ L, s i ≤ g i) (hd : r d ≤ f d)
    (pos : 0 ≤ r d)
    (left : ∀ i ≤ L, R 0 i = s i) (right : ∀ i ≤ L, R i 0 = s i)
    (cut : ∀ i j, i+j+2 ≤ L → R (i+1) (j+1) ≤ s (i+j+2) + R i j / 2)
    (i j : ℕ) (len : i+j+d = L) :
    W * (L:ℝ)^2 * (r d * R i j) ≤ 1458 * M := by
  have hh : R i j ≤ 9 * g (i+j) := seam hg
    (fun v hv => (left v hv).le.trans (upper v hv))
    (fun v hv => (right v hv).le.trans (upper v hv))
    (fun a b h => (cut a b h).trans (add_le_add_right (upper _ h) _)) i j (by omega)
  rw [show i+j = L-d by omega] at hh
  have bound := mul_le_mul hh hd pos (mul_nonneg (by norm_num) (hg.nonneg _))
  have p := pair hu hf hg zf zg sf sg lf lg small lo hi
  have hp := mul_le_mul_of_nonneg_right scale (mul_nonneg (hf.nonneg d) (hg.nonneg (L-d)))
  apply le_of_mul_le_mul_left _ (pow_pos eta_pos t)
  linarith [mul_le_mul_of_nonneg_left bound
    (mul_nonneg hw.le (mul_nonneg (pow_nonneg eta_pos.le t) (sq_nonneg (L:ℝ))))]

/-- The order bound and a concentration bound are alternative ways to
obtain the lower bound on the largest return profile. -/
def Supply {V : Type*} [Fintype V] (L : ℕ) (u : ℝ) (mass : V → ℝ)
    (R : V → ℕ → ℕ → ℝ) : Prop :=
  (4096 * u^L * (Fintype.card V : ℝ) ≤ 1 ∧ ∑ x, mass x = 1) ∨
    ∃ x i j, i+j = L ∧ 9 * (4096 * u^L) ≤ R x i j

structure Scale (L t : ℕ) (u W B : ℝ) : Prop where
  len : 32 ≤ L
  even : ∃ n, L = 2*n
  short : 0 < t
  hi : t ≤ L
  twice : ∃ s, t = 2*s
  base : 7/8 ≤ u
  price : 0 < W
  gap : W * (L:ℝ)^2 * eta^t ≤ u^t
  trim : 81/80 ≤ B*u^2
  budget : 3/4 * B * W + 27/8 * 1458 < 499/500 * W

theorem surplus {V : Type*} [Fintype V] [Nonempty V]
    {L t : ℕ} {u W B : ℝ} (s : Scale L t u W B)
    (r : V → ℕ → ℝ) (R : V → ℕ → ℕ → ℝ) (mass : V → ℝ)
    (supply : Supply L u mass R)
    (spec : ∀ x, Moments L (r x) (mass x))
    (pos : ∀ x d, 0 ≤ r x d)
    (short : ∀ x, r x t = 0)
    (left : ∀ x i, i ≤ L → R x 0 i = r x i)
    (right : ∀ x i, i ≤ L → R x i 0 = r x i)
    (cut : ∀ x i j, i+j+2 ≤ L → R x (i+1) (j+1) ≤ r x (i+j+2) + R x i j / 2) :
    ∃ (x : V) (b c : ℝ), 0 ≤ c ∧
      (∀ y, r y (L-2) ≤ b) ∧
      (∀ y d i j, t ≤ d → t ≤ i+j → i+j+d = L →
        r y d * R x i j ≤ c) ∧
      3/4 * b + 27/8 * (L : ℝ)^2 * c < r x L := by
  classical
  have hl := s.len
  have hu : 0 < u := by linarith [s.base]
  choose H hH using fun x => profile (spec x)
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image (univ : Finset V) (fun u => H u L) univ_nonempty
  let M := H x L
  have top (v : V) : H v L ≤ M := hx v (mem_univ _)
  have nn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos (α:=V))
  have small : 4096 * u^L ≤ M := by
    rcases supply with ⟨le,total⟩|⟨y,i,j,eq,hi⟩
    · apply le_of_mul_le_mul_right _ nn
      refine le.trans ?_
      have sum := sum_le_sum (s := (univ : Finset V))
        (f := mass) (g := fun _ => M) (fun v _ => (hH v).2.2.1.trans (top v))
      rw [total,sum_const,card_univ,nsmul_eq_mul,mul_comm] at sum
      exact sum
    · have h1 := (hH y).2.2.2.1
      have hh := seam (L := L) (R := R y) (hH y).1
        (fun v hv => (left y v hv).le.trans (h1 v hv))
        (fun v hv => (right y v hv).le.trans (h1 v hv))
        (fun a b h => (cut y a b h).trans (add_le_add_right (h1 _ h) _)) i j eq.le
      rw [eq] at hh
      linarith [top y]
  have hm : 0 < M := lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hu L)) small
  have low (v : V) : H v t ≤ 80*eta^t := by
    obtain ⟨a,eq⟩ := s.twice
    have hh := (hH v).2.2.2.2 a (eq.ge.trans s.hi)
    rw [← eq,short v,zero_add] at hh
    exact hh
  have large : 499/500*M ≤ r x L := by
    obtain ⟨a,eq⟩ := s.even
    have hh := (hH x).2.2.2.2 a eq.ge
    rw [← eq] at hh
    change M ≤ _ at hh
    have h1 : 16*eta^32 ≤ (7/8:ℝ)^32 := by norm_num [eta]
    have h2 := pow_le_pow_left₀ eta_pos.le (by unfold eta; linarith [s.base] : eta ≤ u) (L-32)
    have h3 := h1.trans (pow_le_pow_left₀ (by norm_num) s.base 32)
    have h4 := mul_le_mul h3 h2 (pow_nonneg eta_pos.le _) (pow_nonneg hu.le _)
    rw [mul_assoc,← pow_add,← pow_add,show 32+(L-32) = L by omega] at h4
    linarith [pow_pos hu L]
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hw := s.price
  refine ⟨x,B*M,(1458*M)/(W*(L:ℝ)^2),by positivity,?_,?_,?_⟩
  · intro y
    have hh := grow (M := M) hu (hH y).1 (hH y).2.1 (L-2) 2
      (by rw [Nat.sub_add_cancel (by omega)]; exact top y) (by rwa [Nat.sub_add_cancel (by omega)])
    refine ((hH y).2.2.2.1 _ (show L-2 ≤ L by omega)).trans ?_
    apply le_of_mul_le_mul_right _ (pow_pos hu 2)
    linarith [mul_le_mul_of_nonneg_right s.trim hm.le]
  · intro y d i j hd hi ij
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact crossing hu hw (hH y).1 (hH x).1 (hH y).2.1 (hH x).2.1 (low y) (low x)
      (top y) le_rfl small hd (by omega)
      s.gap (hH x).2.2.2.1 ((hH y).2.2.2.1 d (by omega)) (pos y d)
      (left x) (right x) (cut x) i j ij
  · apply lt_of_lt_of_le _ large
    rw [← lt_sub_iff_add_lt',← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right s.budget (mul_pos hm (sq_pos_of_pos hL'))]


end
end Erdos64.Tree

#print axioms Erdos64.Tree.atom
#print axioms Erdos64.Tree.profile
#print axioms Erdos64.Tree.seam
#print axioms Erdos64.Tree.surplus
