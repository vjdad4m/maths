import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary

/-- Sizes: t is the anchor, N the full exterior, r the occupied exterior.
Use weight 3*N on the combined gate score and weight 1 on each exterior
point. Each expression is the resulting score of one trace rank. -/
def jointGateRank (N r a : ℤ) : ℤ :=
  (3*N)*( (2*a-3)*(r+a)-(3-a)) + (2*r-N)*(r+a)-(N-r)

def jointGateTop (N r t : ℤ) : ℤ :=
  (3*N)*(3*(r+t))+(2*r-N)*(r+t)-(N-r)

private theorem affine_integer_nonnegative
    (N M a b : ℤ) (hn : 0≤N) (hm : N≤M)
    (a0 : 0≤a) (atM : 0≤a+M*b) :
    0≤a+N*b := by
  by_cases p : 0≤b
  · exact add_nonneg a0 (mul_nonneg hn p)
  · have h := mul_le_mul_of_nonpos_right hm (le_of_not_ge p)
    omega

theorem jointGateRank_empty_nonpositive (N r : ℤ) (hr : 0≤r) (hN : r≤N) :
    jointGateRank N r 0≤0 := by
  unfold jointGateRank
  have h := mul_le_mul_of_nonneg_left hN hr
  nlinarith

theorem jointGateRank_pair_nonnegative (N r : ℤ) (hn : 0≤N) (hr : 0≤r) :
    0≤jointGateRank N r 2 := by
  unfold jointGateRank
  have h := mul_nonneg hr hn
  nlinarith [sq_nonneg r]

theorem jointGateRank_triple_nonnegative (N r : ℤ) (hn : 0≤N) (hr : 0≤r) :
    0≤jointGateRank N r 3 := by
  unfold jointGateRank
  have h := mul_nonneg hr hn
  nlinarith [sq_nonneg r]

/-- The four possible singleton counts have a uniform joint budget
at arbitrary sizes in the stated ratio range. Extra pairs and triples
can only improve this budget. -/
theorem jointGateRank_floor (N r t : ℤ) (hn : 0≤N) (hr : 0≤r)
    (anchor : 37≤t) (ratio : N≤5*t) :
    0≤jointGateTop N r t+jointGateRank N r 0 ∧
    0≤jointGateTop N r t+jointGateRank N r 0+jointGateRank N r 1 ∧
    0≤jointGateTop N r t+jointGateRank N r 0+2*jointGateRank N r 1+jointGateRank N r 2 ∧
    0≤jointGateTop N r t+jointGateRank N r 0+3*jointGateRank N r 1+
      3*jointGateRank N r 2+jointGateRank N r 3 := by
  have rt : 0≤r*t := mul_nonneg hr (by omega)
  have tt : 0≤t*(t-37) := mul_nonneg (by omega) (by omega)
  have tn : 0≤N*(8*t-21) := mul_nonneg hn (by omega)
  unfold jointGateTop jointGateRank
  constructor
  · have base : 0≤4*r^2+2*r*t+2*r := by nlinarith [sq_nonneg r]
    have endpoint : 0≤(4*r^2+2*r*t+2*r)+(5*t)*(8*t-2*r-11) := by
      nlinarith [sq_nonneg (r-t)]
    have cert := affine_integer_nonnegative N (5*t) (4*r^2+2*r*t+2*r) (8*t-2*r-11)
      hn ratio base endpoint
    nlinarith
  constructor
  · have base : 0≤6*r^2+2*r*t+5*r := by nlinarith [sq_nonneg r]
    have endpoint : 0≤(6*r^2+2*r*t+5*r)+(5*t)*(8*t-6*r-22) := by
      nlinarith [sq_nonneg (3*r-7*t)]
    have cert := affine_integer_nonnegative N (5*t) (6*r^2+2*r*t+5*r) (8*t-6*r-22)
      hn ratio base endpoint
    nlinarith
  constructor
  · have base : 0≤10*r^2+2*r*t+13*r := by nlinarith [sq_nonneg r]
    have endpoint : 0≤(10*r^2+2*r*t+13*r)+(5*t)*(8*t-8*r-33) := by
      nlinarith [sq_nonneg (20*r-38*t+13)]
    have cert := affine_integer_nonnegative N (5*t) (10*r^2+2*r*t+13*r) (8*t-8*r-33)
      hn ratio base endpoint
    nlinarith
  · nlinarith [sq_nonneg r]

#print axioms jointGateRank_floor
end UnionClosedBoundary
