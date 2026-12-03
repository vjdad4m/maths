import RestrainedOrderExact
import BookTail

namespace MaximumMatchingAugment.RestrainedOrderExact
open SimpleGraph Finset
open private two_degree from RestrainedOrderExact

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem chordal (leaf : EndsInLeaf G) : BookTail.Chordal G := by
  classical
  let rank (v : V) : ℕ := if G.degree v≤1 then 1 else 0
  apply BookTail.chordal_of_elimination G rank
  intro v a b va vb ab ra rb
  have high := two_degree G va vb ab
  have low := (leaf v a va).resolve_left (by omega)
  simp [rank,low,show ¬G.degree v≤1 by omega] at ra

#print axioms chordal
end MaximumMatchingAugment.RestrainedOrderExact
