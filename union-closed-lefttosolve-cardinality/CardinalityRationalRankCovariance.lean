import CardinalityRankCovariance
import Mathlib.Data.Rat.Cast.Order

namespace UnionClosedBoundary
open Finset

def ratRankWeightedSum (R : Finset ℕ) (c f : ℕ→ℚ) : ℚ := ∑ a∈R,c a*f a

/-- Weighted Chebyshev inequality on any finite set of ordered ranks. -/
theorem rat_ordered_rank_covariance
    (R : Finset ℕ) (c f g : ℕ→ℚ)
    (c0 : ∀ a∈R,0≤c a)
    (fm : ∀ a∈R,∀ b∈R,a≤b→f a≤f b)
    (gm : ∀ a∈R,∀ b∈R,a≤b→g a≤g b) :
    (ratRankWeightedSum R c f)*(ratRankWeightedSum R c g) ≤
      (∑ a∈R,c a)*ratRankWeightedSum R c (fun a => f a*g a) := by
  classical
  let C := ∑ a∈R,c a
  let W := ratRankWeightedSum R c (fun a => f a*g a)
  let F := ratRankWeightedSum R c f
  let G := ratRankWeightedSum R c g
  have mixed (h k : ℕ→ℚ) :
      (∑ a∈R,∑ b∈R,c a*c b*h a*k b)=ratRankWeightedSum R c h*ratRankWeightedSum R c k := by
    unfold ratRankWeightedSum
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have diag : (∑ a∈R,∑ b∈R,c a*c b*f a*g a)=W*C := by
    unfold W C ratRankWeightedSum
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have diag' : (∑ a∈R,∑ b∈R,c a*c b*f b*g b)=W*C := by
    rw [sum_comm]
    calc
      _ = ∑ a∈R,∑ b∈R,c a*c b*f a*g a := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        ring
      _ = _ := diag
  have swap : (∑ a∈R,∑ b∈R,c a*c b*f b*g a)=G*F := by
    calc
      _ = ∑ a∈R,∑ b∈R,c a*c b*g a*f b := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        ring
      _ = _ := mixed g f
  have nn : 0≤∑ a∈R,∑ b∈R,c a*c b*((f a-f b)*(g a-g b)) := by
    apply sum_nonneg
    intro a ha
    apply sum_nonneg
    intro b hb
    apply mul_nonneg (mul_nonneg (c0 a ha) (c0 b hb))
    rcases le_total a b with ab|ba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (fm a ha b hb ab))
        (sub_nonpos.mpr (gm a ha b hb ab))
    · exact mul_nonneg (sub_nonneg.mpr (fm b hb a ha ba)) (sub_nonneg.mpr (gm b hb a ha ba))
  have e :
      (∑ a∈R,∑ b∈R,c a*c b*((f a-f b)*(g a-g b))) =
        W*C+W*C-F*G-G*F := by
    calc
      _ = ∑ a∈R,∑ b∈R,(c a*c b*f a*g a+c a*c b*f b*g b-c a*c b*f a*g b-c a*c b*f b*g a) := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        ring
      _ = _ := by
        simp only [sum_add_distrib,sum_sub_distrib,diag,diag',swap,mixed]
        rfl
  rw [e] at nn
  change F*G≤C*W
  rw [mul_comm C W]
  rw [mul_comm G F] at nn
  have h : (2:ℚ)*(F*G)≤(2:ℚ)*(W*C) := by
    apply sub_nonneg.mp
    convert nn using 1; ring
  exact le_of_mul_le_mul_left h (by decide)

def ratRankWeightedProduct (R S : Finset ℕ) (c d : ℕ→ℚ) (f : ℕ→ℕ→ℚ) : ℚ :=
  ratRankWeightedSum R c (fun a => ratRankWeightedSum S d (f a))

/-- Positive covariance on a product of two independent ordered ranks. -/
theorem rat_product_rank_covariance
    (R S : Finset ℕ) (c d : ℕ→ℚ) (f g : ℕ→ℕ→ℚ)
    (c0 : ∀ a∈R,0≤c a) (d0 : ∀ b∈S,0≤d b)
    (fm₁ : ∀ b∈S,∀ a∈R,∀ a'∈R,a≤a'→f a b≤f a' b)
    (fm₂ : ∀ a∈R,∀ b∈S,∀ b'∈S,b≤b'→f a b≤f a b')
    (gm₁ : ∀ b∈S,∀ a∈R,∀ a'∈R,a≤a'→g a b≤g a' b)
    (gm₂ : ∀ a∈R,∀ b∈S,∀ b'∈S,b≤b'→g a b≤g a b') :
    ratRankWeightedProduct R S c d f*ratRankWeightedProduct R S c d g ≤
      ((∑ a∈R,c a)*(∑ b∈S,d b))*ratRankWeightedProduct R S c d (fun a b => f a b*g a b) := by
  let C := ∑ a∈R,c a
  let D := ∑ b∈S,d b
  let F (a : ℕ) := ratRankWeightedSum S d (f a)
  let G (a : ℕ) := ratRankWeightedSum S d (g a)
  let H (a : ℕ) := ratRankWeightedSum S d (fun b => f a b*g a b)
  have ff (a : ℕ) (ha : a∈R) (b : ℕ) (hb : b∈R) (ab : a≤b) : F a≤F b := by
    unfold F ratRankWeightedSum
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (fm₁ i hi a ha b hb ab) (d0 i hi))
  have gg (a : ℕ) (ha : a∈R) (b : ℕ) (hb : b∈R) (ab : a≤b) : G a≤G b := by
    unfold G ratRankWeightedSum
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (gm₁ i hi a ha b hb ab) (d0 i hi))
  have one := rat_ordered_rank_covariance R c F G c0 ff gg
  have localH (a : ℕ) (h : a∈R) : F a*G a≤D*H a :=
    rat_ordered_rank_covariance S d (f a) (g a) d0 (fm₂ a h) (gm₂ a h)
  have e : ratRankWeightedSum R c (fun a => F a*G a)≤D*ratRankWeightedSum R c H := by
    unfold ratRankWeightedSum
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    calc
      _ ≤ c a*(D*H a) := mul_le_mul_of_nonneg_left (localH a ha) (c0 a ha)
      _ = _ := by ring
  change ratRankWeightedSum R c F*ratRankWeightedSum R c G≤(C*D)*ratRankWeightedSum R c H
  have top := mul_le_mul_of_nonneg_left e (show 0≤C from sum_nonneg c0)
  exact one.trans (by simpa only [mul_assoc] using top)

/-- Transport a monotone product-rank score from reference
masses to observed masses. Divide only by the positive rank
masses; the proof is exact over the rationals. -/
theorem rat_rank_score_of_normalized_product
    (R S : Finset ℕ) (rN : R.Nonempty) (sN : S.Nonempty)
    (c d : ℕ→ℚ) (obs w : ℕ→ℕ→ℚ)
    (cpos : ∀ a∈R,0<c a) (dpos : ∀ b∈S,0<d b)
    (on : ∀ a∈R,∀ b∈S,0≤obs a b)
    (mono₁ : ∀ b∈S,∀ a∈R,∀ a'∈R,a≤a'→w a b≤w a' b)
    (mono₂ : ∀ a∈R,∀ b∈S,∀ b'∈S,b≤b'→w a b≤w a b')
    (rmono₁ : ∀ b∈S,∀ a∈R,∀ a'∈R,a≤a'→
      obs a b/(c a*d b)≤obs a' b/(c a'*d b))
    (rmono₂ : ∀ a∈R,∀ b∈S,∀ b'∈S,b≤b'→
      obs a b/(c a*d b)≤obs a b'/(c a*d b'))
    (ref : 0≤ratRankWeightedProduct R S c d w) :
    0≤∑ a∈R,∑ b∈S,obs a b*w a b := by
  let f (a b : ℕ) := obs a b/(c a*d b)
  have ff : 0≤ratRankWeightedProduct R S c d f := by
    unfold ratRankWeightedProduct ratRankWeightedSum
    exact sum_nonneg (fun a ar => mul_nonneg (cpos a ar).le
      (sum_nonneg (fun b bs => mul_nonneg (dpos b bs).le
        (div_nonneg (on a ar b bs) (mul_nonneg (cpos a ar).le (dpos b bs).le)))))
  have cov := rat_product_rank_covariance R S c d f w
    (fun a ar => (cpos a ar).le) (fun b bs => (dpos b bs).le)
    rmono₁ rmono₂ mono₁ mono₂
  have canon :
      ratRankWeightedProduct R S c d (fun a b => f a b*w a b)=
        ∑ a∈R,∑ b∈S,obs a b*w a b := by
    unfold ratRankWeightedProduct ratRankWeightedSum
    apply sum_congr rfl
    intro a ar
    rw [mul_sum]
    apply sum_congr rfl
    intro b bs
    have cne : c a≠0 := (cpos a ar).ne'
    have dne : d b≠0 := (dpos b bs).ne'
    dsimp [f]
    calc
      _ = (c a*d b)*(obs a b/(c a*d b))*w a b := by ring
      _ = (obs a b/(c a*d b)*(c a*d b))*w a b := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (mul_ne_zero cne dne)]
  have pos : 0<(∑ a∈R,c a)*(∑ b∈S,d b) :=
    mul_pos (sum_pos cpos rN) (sum_pos dpos sN)
  have t := (mul_nonneg ff ref).trans cov
  rw [canon] at t
  by_contra! bad
  exact (mul_neg_of_pos_of_neg pos bad).not_ge t

#print axioms rat_ordered_rank_covariance
#print axioms rat_product_rank_covariance
#print axioms rat_rank_score_of_normalized_product
end UnionClosedBoundary
