import TreeStars
import TreeCycles

/-!
# Prescribed simple cycle lengths at doubly logarithmic girth
The graph can be irregular or disconnected.
-/
namespace Erdos64.Tree
open Finset Matrix SimpleGraph Walks
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def indicator (x : V) := fun a : G.Dart => read G a x
def centered (x : V) := fun a : G.Dart => indicator G x a - stationary G x

theorem indicator_sum (x : V) : ∑ a, indicator G x a = (G.degree x : ℝ) := by
  simp only [indicator,read,of_apply,← sum_filter,sum_const,nsmul_eq_mul,
    dart_fst_fiber_card_eq_degree,mul_one]

variable {G}

theorem centered_sum (h : 3 ≤ G.minDegree) (x : V) : ∑ a, centered G x a = 0 := by
  haveI := darts_nonempty h
  have hn : (Fintype.card G.Dart : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centered,sum_sub_distrib,indicator_sum,sum_const,card_univ,nsmul_eq_mul,
    stationary,mul_div_cancel₀ _ hn,sub_self]

theorem center_act (x : V) {X : Kernel G.Dart}
    (b : Balanced X) (a : G.Dart) :
    (X *ᵥ centered G x) a = (X *ᵥ indicator G x) a - stationary G x := by
  simp only [mulVec,dotProduct,centered,mul_sub,sum_sub_distrib,← sum_mul,b.rows,one_mul]

theorem center_fixed (h : 3 ≤ G.minDegree) (x : V) :
    same G *ᵥ centered G x = centered G x := by
  have hh : same G * read G = read G := by
    rw [← rs,Matrix.mul_assoc,sr h,Matrix.mul_one]
  funext a
  rw [center_act x (same_balanced h)]
  change (same G * read G) a x - _ = _
  rw [hh]
  rfl

theorem indicator_corr (h : 3 ≤ G.minDegree) (x : V) (n : ℕ) :
    indicator G x ⬝ᵥ (transition G^n) *ᵥ indicator G x = G.degree x * ret G x n := by
  have hd : (G.degree x : ℝ) ≠ 0 := by
    have hh := large h x
    exact_mod_cast (show G.degree x ≠ 0 by omega)
  rw [ret,prob,Matrix.mul_assoc,Matrix.mul_apply,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc]
  have hh : G.degree x * start G x a = indicator G x a := by
    by_cases he : x = a.fst
    · simp [start,indicator,read,← he,hd]
    · simp [start,indicator,read,he,Ne.symm he]
  rw [hh]
  rfl

theorem center_corr (h : 3 ≤ G.minDegree) (x : V) (n : ℕ) :
    centered G x ⬝ᵥ (transition G^n) *ᵥ centered G x =
      G.degree x * (ret G x n - stationary G x) := by
  have b := (trans_balanced h).power n
  have hh : ∑ a, ((transition G^n) *ᵥ centered G x) a = 0 := by
    simp only [mulVec,dotProduct]
    rw [sum_comm]
    simp only [← sum_mul,b.cols,one_mul,centered_sum h]
  rw [mul_sub,← indicator_corr h]
  unfold dotProduct
  conv_lhs =>
    arg 2; ext a
    rw [show centered G x a = indicator G x a - stationary G x from rfl,sub_mul]
  rw [sum_sub_distrib,← mul_sum,hh,mul_zero,sub_zero]
  simp only [center_act x b,mul_sub,sum_sub_distrib,← sum_mul,indicator_sum]

theorem moments (h : 3 ≤ G.minDegree) (x : V) (L : ℕ) :
    Moments L (ret G x) (stationary G x) := by
  let v := centered G x
  let M := model h
  have fix : same G *ᵥ v = v := center_fixed h x
  have hC : M.C *ᵥ v = v := (stars_fixed h 1 (rootC G) v fix).trans (one_smul _ _)
  have hD : M.D *ᵥ v = 0 := (stars_fixed h 0 (rootD G) v fix).trans (zero_smul _ _)
  have hB : M.B *ᵥ v = v := by
    change block G *ᵥ v = v
    rw [block_stars h,stars_fixed h _ _ v fix,one_smul]
  have hq : (0 : ℝ) < G.degree x := by
    have hh := large h x
    exact_mod_cast (show 0 < G.degree x by omega)
  apply of_quadrature L _ _ _ (by unfold stationary; positivity) hq
    (by rw [ret,prob_zero h,Matrix.one_apply_eq]) (M.T L) (M.T_sym L)
    (M.vec v L) (M.first v hC hD hB L) (M.recurrence v L)
  intro n _
  rw [M.corr v hC]
  exact center_corr h x n

end
end Erdos64.Tree

namespace Erdos64.Tree
open SimpleGraph

theorem relax_gap {L k t : ℕ} {u W : ℝ} (le : L ≤ 2^k) (hw : 0 ≤ W)
    (bound : W * ((2^k : ℕ) : ℝ)^2 * eta^t ≤ u^t) :
    W * (L:ℝ)^2 * eta^t ≤ u^t := by
  refine le_trans ?_ bound
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg eta_pos.le _)
  apply mul_le_mul_of_nonneg_left _ hw
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le) _

/-- Any even target in the stated range. -/
theorem prescribed {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (h : G.minDegree ≥ 3) (k m L : ℕ) (even : ∃ n, L = 2*n)
    (size : Fintype.card V ≤ 2^m) (len : 36*(m+12) ≤ L)
    (lo : 6*k+48 ≤ L) (hi : L ≤ 2^k)
    (g : ∀ x (p : G.Walk x x), p.IsCycle → 6*k+48 < p.length) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = L := by
  classical
  have s : Scale L (6*k+48) delta 65536 (11/10) :=
    ⟨by omega,even,by omega,lo,⟨3*k+24,by omega⟩,by norm_num [delta],by norm_num,
      relax_gap hi (by norm_num) (gap_scale k),by norm_num [delta],by norm_num⟩
  exact single_of_moments h s (Or.inl ⟨size_scale size len,mass_one h⟩) g
    (fun x => moments h x _)

theorem local_scale (k : ℕ) :
    1048576 * ((2^k : ℕ) : ℝ)^2 * eta^(12*k+120) ≤ (7/8:ℝ)^(12*k+120) := by
  have h : 2 * eta^6 ≤ (7/8:ℝ)^6 := by norm_num [eta]
  have p := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (pow_nonneg eta_pos.le 6)) h (k*2+20)
  rw [mul_pow,← pow_mul,← pow_mul,pow_add (2:ℝ) (k*2) 20,pow_mul (2:ℝ) k 2,
    show 6*(k*2+20) = 12*k+120 by omega] at p
  rw [Nat.cast_pow,Nat.cast_ofNat]
  linarith

/-- The order-independent variant needs one large two-segment return probability. -/
theorem of_seam {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h : G.minDegree ≥ 3) (k L : ℕ) (even : ∃ n, L = 2*n)
    (lo : 12*k+120 ≤ L) (hi : L ≤ 2^k)
    (g : ∀ x (p : G.Walk x x), p.IsCycle → 12*k+120 < p.length)
    (supply : ∃ x i j, i+j = L ∧ 9 * (4096 * (7/8:ℝ)^L) ≤ seamRet G x i j) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = L := by
  have s : Scale L (12*k+120) (7/8) 1048576 (1323/1000) :=
    ⟨by omega,even,by omega,lo,⟨6*k+60,by omega⟩,le_rfl,by norm_num,
      relax_gap hi (by norm_num) (local_scale k),by norm_num,by norm_num⟩
  exact single_of_moments h s (Or.inr supply) g (fun x => moments h x _)

/-- A simple cycle of the requested length for any order and girth satisfying the bounds. -/
theorem single {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (h : G.minDegree ≥ 3) (k m : ℕ)
    (size : Fintype.card V ≤ 2^m) (len : 36*(m+12) ≤ 2^k)
    (g : ∀ x (p : G.Walk x x), p.IsCycle → 6*k+48 < p.length) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 2^k := by
  have hk : 1 ≤ k := by
    by_contra ht
    have := show k = 0 by omega
    simp [this] at len
    omega
  have even : ∃ n, 2^k = 2*n := by
    refine ⟨2^(k-1),?_⟩
    conv_lhs => rw [show k = k-1+1 by omega,pow_succ']
  apply prescribed G h k m (2^k) even size len _ le_rfl g
  by_cases h : k ≤ 20
  · omega
  have big (a : ℕ) : 6*a+48 ≤ 2^a ∨ a ≤ 20 := by
    induction a with
    | zero => omega
    | succ a ih =>
      rcases ih with ih | ih
      · rw [pow_succ]; omega
      · by_cases he : a = 20
        · subst a; decide
        · omega
  exact (big k).resolve_right h

theorem power_cycle {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (h : G.minDegree ≥ 3) (k m : ℕ)
    (size : Fintype.card V ≤ 2^m) (len : 36*(m+12) ≤ 2^k)
    (g : ∀ x (p : G.Walk x x), p.IsCycle → 6*k+48 < p.length) :
    ∃ (e : ℕ) (v : V) (p : G.Walk v v), e ≥ 2 ∧ p.IsCycle ∧ p.length = 2^e := by
  obtain ⟨v,p,hc,hp⟩ := single G h k m size len g
  refine ⟨k,v,p,?_,hc,hp⟩
  by_contra ht
  have : k = 0 ∨ k = 1 := by omega
  rcases this with hk | hk <;> simp [hk] at len <;> omega

end Erdos64.Tree

#print axioms Erdos64.Tree.of_quadrature
#print axioms Erdos64.Tree.Model.recurrence
#print axioms Erdos64.Tree.moments
#print axioms Erdos64.Tree.prescribed
#print axioms Erdos64.Tree.of_seam
#print axioms Erdos64.Tree.single
#print axioms Erdos64.Tree.power_cycle
