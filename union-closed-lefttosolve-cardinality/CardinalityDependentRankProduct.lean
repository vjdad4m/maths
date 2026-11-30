import CardinalityFiniteRankProduct
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace UnionClosedBoundary
open Finset

def ratPiSum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι→Type*} [∀ i,Fintype (α i)]
    (c : ∀ i,α i→ℚ) (f : (∀ i,α i)→ℚ) : ℚ :=
  ∑ x : (∀ i,α i),(∏ i,c i (x i))*f x

theorem rat_pi_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι→Type*} [∀ i,Fintype (α i)]
    (c : ∀ i,α i→ℚ) : ratPiSum c (fun _ => 1)=∏ i,∑ a : α i,c i a := by
  classical
  simp only [ratPiSum,mul_one]
  exact (Fintype.prod_sum c).symm

theorem rat_pi_sum_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι→Type*} [∀ i,Fintype (α i)]
    (c h : ∀ i,α i→ℚ) :
    ratPiSum c (fun x => ∏ i,h i (x i))=∏ i,∑ a : α i,c i a*h i a := by
  classical
  unfold ratPiSum
  simp_rw [←prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => c i a*h i a)).symm

theorem rat_pi_sum_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι→Type*} [∀ i,Fintype (α i)] (c : ∀ i,α i→ℚ)
    (b : ℚ) (f : (∀ i,α i)→ℚ) :
    ratPiSum c (fun x => b*f x)=b*ratPiSum c f := by
  unfold ratPiSum
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem rat_pi_sum_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι→Type*} [∀ i,Fintype (α i)] (c : ∀ i,α i→ℚ)
    (f g : (∀ i,α i)→ℚ) :
    ratPiSum c (fun x => f x-g x)=ratPiSum c f-ratPiSum c g := by
  simp only [ratPiSum,mul_sub,sum_sub_distrib]

theorem rat_pi_sum_finset {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι→Type*} [∀ i,Fintype (α i)] (c : ∀ i,α i→ℚ)
    (u : Finset γ) (f : γ→(∀ i,α i)→ℚ) :
    ratPiSum c (fun x => ∑ a∈u,f a x)=∑ a∈u,ratPiSum c (f a) := by
  simp_rw [ratPiSum,mul_sum]
  exact sum_comm

theorem rat_pi_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι→Type*} [∀ i,Fintype (α i)]
    (c : ∀ i,α i→ℚ) (p : ∀ i a,0≤c i a)
    (f g : (∀ i,α i)→ℚ) (h : ∀ x,f x≤g x) : ratPiSum c f≤ratPiSum c g := by
  unfold ratPiSum
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg (fun i _ => p i (x i))))

theorem rat_pi_sum_cons {n : ℕ} {α : Fin (n+1)→Type*} [∀ i,Fintype (α i)]
    (c : ∀ i,α i→ℚ) (f : (∀ i,α i)→ℚ) :
    ratPiSum c f = ∑ x : α 0,c 0 x*ratPiSum (fun i : Fin n => c i.succ) (fun y => f (Fin.cons x y)) := by
  classical
  unfold ratPiSum
  rw [←(Fin.consEquiv α).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  change (c 0 x * (∏ i : Fin n,c i.succ (y i))) * f (Fin.cons x y) = _
  ring

/-- Association on a product of a finite number of independent chains,
with a possibly different type and mass function at each coordinate. -/
theorem rat_pi_covariance {n : ℕ} {α : Fin n→Type*} [∀ i,Fintype (α i)] [∀ i,LinearOrder (α i)]
    (c : ∀ i,α i→ℚ) (p : ∀ i a,0≤c i a)
    (f g : (∀ i,α i)→ℚ) (fm : Monotone f) (gm : Monotone g) :
    ratPiSum c f*ratPiSum c g≤(∏ i,∑ a : α i,c i a)*ratPiSum c (fun x => f x*g x) := by
  induction n with
  | zero =>
    simp [ratPiSum]
  | succ n ih =>
    let d (i : Fin n) := c i.succ
    let M := ∏ i : Fin n,∑ a : α i.succ,d i a
    let F (x : α 0) := ratPiSum d (fun y => f (Fin.cons x y))
    let G (x : α 0) := ratPiSum d (fun y => g (Fin.cons x y))
    let H (x : α 0) := ratPiSum d (fun y => f (Fin.cons x y)*g (Fin.cons x y))
    have cons_le (a b : α 0) (h : a≤b) (u v : ∀ i : Fin n,α i.succ) (uv : u≤v) :
        Fin.cons a u≤Fin.cons b v := by
      intro i
      cases i using Fin.cases
      · simpa only [Fin.cons_zero] using h
      · simpa only [Fin.cons_succ] using uv _
    have pd (i : Fin n) (a : α i.succ) : 0≤d i a := p _ _
    have fg (x : α 0) : F x*G x≤M*H x :=
      ih d pd _ _ (fun u v uv => fm (cons_le x x le_rfl u v uv))
        (fun u v uv => gm (cons_le x x le_rfl u v uv))
    have fK (x y : α 0) (xy : x≤y) : F x≤F y :=
      rat_pi_sum_le d pd _ _ (fun u => fm (cons_le x y xy u u le_rfl))
    have gK (x y : α 0) (xy : x≤y) : G x≤G y :=
      rat_pi_sum_le d pd _ _ (fun u => gm (cons_le x y xy u u le_rfl))
    have fkg := rat_chain_covariance (univ : Finset (α 0)) (c 0) F G
      (fun x _ => p 0 x) (fun x _ y _ => fK x y) (fun x _ y _ => gK x y)
    have z : ratChainSum univ (c 0) (fun x => F x*G x)≤M*ratChainSum univ (c 0) H := by
      unfold ratChainSum
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      calc
        _ ≤ c 0 x*(M*H x) := mul_le_mul_of_nonneg_left (fg x) (p _ _)
        _ = _ := by ring
    rw [rat_pi_sum_cons,rat_pi_sum_cons,rat_pi_sum_cons,Fin.prod_univ_succ]
    change ratChainSum univ (c 0) F*ratChainSum univ (c 0) G ≤
      ((∑ x : α 0,c 0 x)*M)*ratChainSum univ (c 0) H
    rw [mul_assoc]
    exact fkg.trans (mul_le_mul_of_nonneg_left z (sum_nonneg (fun x _ => p 0 x)))

theorem rat_pi_score_nonnegative {n : ℕ} {α : Fin n→Type*} [∀ i,Fintype (α i)] [∀ i,LinearOrder (α i)]
    (c : ∀ i,α i→ℚ) (p : ∀ i a,0≤c i a) (mass : 0<∏ i,∑ a : α i,c i a)
    (f g : (∀ i,α i)→ℚ) (fm : Monotone f) (gm : Monotone g)
    (fp : ∀ x,0≤f x) (gp : 0≤ratPiSum c g) :
    0≤ratPiSum c (fun x => f x*g x) := by
  have f0 : 0≤ratPiSum c f := sum_nonneg (fun x _ => mul_nonneg
    (prod_nonneg (fun i _ => p i (x i))) (fp x))
  exact nonneg_of_mul_nonneg_right ((mul_nonneg f0 gp).trans (rat_pi_covariance c p f g fm gm)) mass

#print axioms rat_pi_covariance
#print axioms rat_pi_score_nonnegative
end UnionClosedBoundary
