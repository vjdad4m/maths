import CardinalityWeightedRankComparison

namespace UnionClosedBoundary
open Finset

def rankWeightedSum (R : Finset ℕ) (c f : ℕ→ℤ) : ℤ := ∑ a∈R,c a*f a

/-- Weighted Chebyshev inequality on any finite set of ordered ranks. -/
theorem ordered_rank_covariance
    (R : Finset ℕ) (c f g : ℕ→ℤ)
    (c0 : ∀ a∈R,0≤c a)
    (fm : ∀ a∈R,∀ b∈R,a≤b→f a≤f b)
    (gm : ∀ a∈R,∀ b∈R,a≤b→g a≤g b) :
    (rankWeightedSum R c f)*(rankWeightedSum R c g) ≤
      (∑ a∈R,c a)*rankWeightedSum R c (fun a => f a*g a) := by
  classical
  let C := ∑ a∈R,c a
  let W := rankWeightedSum R c (fun a => f a*g a)
  let F := rankWeightedSum R c f
  let G := rankWeightedSum R c g
  have mixed (h k : ℕ→ℤ) :
      (∑ a∈R,∑ b∈R,c a*c b*h a*k b)=rankWeightedSum R c h*rankWeightedSum R c k := by
    unfold rankWeightedSum
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have diag : (∑ a∈R,∑ b∈R,c a*c b*f a*g a)=W*C := by
    unfold W C rankWeightedSum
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
  omega

def rankWeightedProduct (R S : Finset ℕ) (c d : ℕ→ℤ) (f : ℕ→ℕ→ℤ) : ℤ :=
  rankWeightedSum R c (fun a => rankWeightedSum S d (f a))

/-- Positive covariance on a product of two independent ordered ranks. -/
theorem product_rank_covariance
    (R S : Finset ℕ) (c d : ℕ→ℤ) (f g : ℕ→ℕ→ℤ)
    (c0 : ∀ a∈R,0≤c a) (d0 : ∀ b∈S,0≤d b)
    (fm₁ : ∀ b∈S,∀ a∈R,∀ a'∈R,a≤a'→f a b≤f a' b)
    (fm₂ : ∀ a∈R,∀ b∈S,∀ b'∈S,b≤b'→f a b≤f a b')
    (gm₁ : ∀ b∈S,∀ a∈R,∀ a'∈R,a≤a'→g a b≤g a' b)
    (gm₂ : ∀ a∈R,∀ b∈S,∀ b'∈S,b≤b'→g a b≤g a b') :
    rankWeightedProduct R S c d f*rankWeightedProduct R S c d g ≤
      ((∑ a∈R,c a)*(∑ b∈S,d b))*rankWeightedProduct R S c d (fun a b => f a b*g a b) := by
  let C := ∑ a∈R,c a
  let D := ∑ b∈S,d b
  let F (a : ℕ) := rankWeightedSum S d (f a)
  let G (a : ℕ) := rankWeightedSum S d (g a)
  let H (a : ℕ) := rankWeightedSum S d (fun b => f a b*g a b)
  have ff (a : ℕ) (ha : a∈R) (b : ℕ) (hb : b∈R) (ab : a≤b) : F a≤F b := by
    unfold F rankWeightedSum
    exact sum_le_sum (fun i hi => Int.mul_le_mul_of_nonneg_left (fm₁ i hi a ha b hb ab) (d0 i hi))
  have gg (a : ℕ) (ha : a∈R) (b : ℕ) (hb : b∈R) (ab : a≤b) : G a≤G b := by
    unfold G rankWeightedSum
    exact sum_le_sum (fun i hi => Int.mul_le_mul_of_nonneg_left (gm₁ i hi a ha b hb ab) (d0 i hi))
  have one := ordered_rank_covariance R c F G c0 ff gg
  have localH (a : ℕ) (h : a∈R) : F a*G a≤D*H a :=
    ordered_rank_covariance S d (f a) (g a) d0 (fm₂ a h) (gm₂ a h)
  have e : rankWeightedSum R c (fun a => F a*G a)≤D*rankWeightedSum R c H := by
    unfold rankWeightedSum
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    calc
      _ ≤ c a*(D*H a) := Int.mul_le_mul_of_nonneg_left (localH a ha) (c0 a ha)
      _ = _ := by ring
  change rankWeightedSum R c F*rankWeightedSum R c G≤(C*D)*rankWeightedSum R c H
  have top := Int.mul_le_mul_of_nonneg_left e (show 0≤C from sum_nonneg c0)
  exact one.trans (by simpa only [mul_assoc] using top)

#print axioms ordered_rank_covariance
#print axioms product_rank_covariance
end UnionClosedBoundary
