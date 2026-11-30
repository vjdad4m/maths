import CardinalityFiniteLPTripleCredit

namespace UnionClosedBoundary.FiniteMask
open Finset

def tripleFixedCoeff {n : ℕ} (i j k : Fin n) (a : ℕ) : ℤ :=
  -singletonMaskScore i a - singletonMaskScore j a - singletonMaskScore k a -
    tripleDisjointWeight i j k a

theorem lpFixedTriple_rowValid {n s H S} (M : ShapeLPModel n s H S)
    (i j k : Fin n) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (known : tripleAnchorMask i j k ∈ H ∨ (tripleAnchorMask i j k,true) ∈ S) :
    lpEval n M.v (tripleFixedCoeff i j k) ≤ 0 := by
  have yes : M.v (tripleAnchorMask i j k)=1 := known.elim (fun h => M.known _ h)
    (fun h => M.fixed _ true h)
  have g := model_triple_disjoint_credit M i j k ij ik jk yes
  unfold lpEval at g
  unfold lpEval tripleFixedCoeff
  simp only [sub_mul,neg_mul,sum_sub_distrib,sum_neg_distrib]
  omega

#print axioms lpFixedTriple_rowValid
end UnionClosedBoundary.FiniteMask
