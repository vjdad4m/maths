import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace MaximumMatchingAugment
open SimpleGraph Finset
variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cubic_order_even (r : G.IsRegularOfDegree 3) : Fintype.card V%2=0 := by
  have h := G.sum_degrees_eq_twice_card_edges
  have dr (v : V) : G.degree v=3 := r v
  simp only [dr,sum_const,card_univ,nsmul_eq_mul] at h
  have h2 := congrArg (fun n : ℕ => n%2) h
  simpa [Nat.mul_mod] using h2

/-- The asserted equality means the order is twice an integer plus one. -/
theorem row5085 {m : ℕ} (h : 2*m+1=Fintype.card V) : ¬G.IsRegularOfDegree 3 := by
  intro r
  have even := cubic_order_even G r
  omega

#print axioms row5085
end MaximumMatchingAugment
