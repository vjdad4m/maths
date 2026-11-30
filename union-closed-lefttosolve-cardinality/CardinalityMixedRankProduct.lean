import CardinalityDependentRankProduct

namespace UnionClosedBoundary
open Finset

/-- A local positive covariance rule, allowing an inclusion-monotone
test to be compared against a test depending only on rank. -/
def ratMixedAssociated {α : Type*} [Fintype α] [Preorder α]
    (c : α→ℚ) (r : α→ℕ) : Prop :=
  ∀ f g : α→ℚ, Monotone f → (∀ x y,r x≤r y→g x≤g y) →
    ratChainSum univ c f*ratChainSum univ c g≤(∑ x,c x)*ratChainSum univ c (fun x => f x*g x)

/-- One coordinate can compare a monotone test against a rank-monotone test. -/
theorem rat_pi_mixed_covariance {n : ℕ} {α : Fin n→Type*} [∀ i,Fintype (α i)] [∀ i,Preorder (α i)]
    (c : ∀ i,α i→ℚ) (r : ∀ i,α i→ℕ) (p : ∀ i a,0≤c i a)
    (assoc : ∀ i,ratMixedAssociated (c i) (r i))
    (f g : (∀ i,α i)→ℚ) (fm : Monotone f) (gm : ∀ x y,(∀ i,r i (x i)≤r i (y i))→g x≤g y) :
    ratPiSum c f*ratPiSum c g≤(∏ i,∑ a : α i,c i a)*ratPiSum c (fun x => f x*g x) := by
  induction n with
  | zero =>
    simp [ratPiSum]
  | succ n ih =>
    let d (i : Fin n) := c i.succ
    let e (i : Fin n) := r i.succ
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
    have ranked_le (a b : α 0) (h : r 0 a≤r 0 b) (u v : ∀ i : Fin n,α i.succ)
        (uv : ∀ i,e i (u i)≤e i (v i)) :
        ∀ i,r i (Fin.cons a u i)≤r i (Fin.cons b v i) := by
      intro i
      cases i using Fin.cases
      · simpa only [Fin.cons_zero] using h
      · simpa only [Fin.cons_succ] using uv _
    have pd (i : Fin n) (a : α i.succ) : 0≤d i a := p _ _
    have fg (x : α 0) : F x*G x≤M*H x :=
      ih d e pd (fun i => assoc i.succ) _ _ (fun u v uv => fm (cons_le x x le_rfl u v uv))
        (fun u v uv => gm _ _ (ranked_le x x le_rfl u v uv))
    have fK (x y : α 0) (xy : x≤y) : F x≤F y :=
      rat_pi_sum_le d pd _ _ (fun u => fm (cons_le x y xy u u le_rfl))
    have gK (x y : α 0) (xy : r 0 x≤r 0 y) : G x≤G y :=
      rat_pi_sum_le d pd _ _ (fun u => gm _ _ (ranked_le x y xy u u (fun _ => le_rfl)))
    have fkg := assoc 0 F G fK gK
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

theorem rat_pi_mixed_score_nonnegative {n : ℕ} {α : Fin n→Type*} [∀ i,Fintype (α i)] [∀ i,Preorder (α i)]
    (c : ∀ i,α i→ℚ) (r : ∀ i,α i→ℕ) (p : ∀ i a,0≤c i a)
    (assoc : ∀ i,ratMixedAssociated (c i) (r i)) (mass : 0<∏ i,∑ a : α i,c i a)
    (f g : (∀ i,α i)→ℚ) (fm : Monotone f) (gm : ∀ x y,(∀ i,r i (x i)≤r i (y i))→g x≤g y)
    (fp : ∀ x,0≤f x) (gp : 0≤ratPiSum c g) :
    0≤ratPiSum c (fun x => f x*g x) := by
  have f0 : 0≤ratPiSum c f := sum_nonneg (fun x _ => mul_nonneg
    (prod_nonneg (fun i _ => p i (x i))) (fp x))
  exact nonneg_of_mul_nonneg_right ((mul_nonneg f0 gp).trans (rat_pi_mixed_covariance c r p assoc f g fm gm)) mass

#print axioms rat_pi_mixed_covariance
#print axioms rat_pi_mixed_score_nonnegative
end UnionClosedBoundary
