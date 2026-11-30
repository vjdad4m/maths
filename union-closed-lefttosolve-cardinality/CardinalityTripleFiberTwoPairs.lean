import CardinalityTripleFiberDeficit
import Mathlib.Data.Fintype.Powerset

namespace UnionClosedBoundary
open Finset
set_option maxHeartbeats 9000000
set_option maxRecDepth 25000

private def threeSlope (Q : Finset (Fin 3)) : ℤ := 2*(Q.card:ℤ)-3
private def threeOffset (Q : Finset (Fin 3)) : ℤ :=
  threeSlope Q*(Q.card:ℤ) - (3-(Q.card:ℤ))

private theorem nonnegative_two_pairs_audit :
    ∀ H : Finset (Finset (Fin 3)), (univ : Finset (Fin 3))∈H →
    (∀ A∈H,∀ B∈H,A∪B∈H) → 2≤(H.filter (fun A => A.card=2)).card →
    (0≤∑ Q∈H, threeSlope Q) ∧ 0≤∑ Q∈H,threeOffset Q := by
  decide +kernel

/-- Any union-closed outside fiber with the full triple and at least
two of its pair traces has no score deficit, at every outside size. -/
theorem singleton_three_fiber_two_pairs (r : ℕ) (H : Finset (Finset (Fin 3)))
    (top : (univ : Finset (Fin 3))∈H) (closed : ∀ A∈H,∀ B∈H,A∪B∈H)
    (pairs : 2≤(H.filter (fun A => A.card=2)).card) :
    0≤∑ Q∈H,blockFiberWeight (fun _ => 1) r Q := by
  classical
  obtain ⟨sm,of⟩ := nonnegative_two_pairs_audit H top closed pairs
  have w (Q : Finset (Fin 3)) :
      blockFiberWeight (fun _ => 1) r Q = (r:ℤ)*threeSlope Q+threeOffset Q := by
    rw [blockFiberWeight_rank]
    rw [show (∑ i∈Q,(1:ℕ))=Q.card by simp,Nat.cast_add]
    simp only [threeOffset,threeSlope]
    ring
  rw [sum_congr rfl (fun Q _ => w Q),sum_add_distrib,←mul_sum]
  exact add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) sm) of

#print axioms singleton_three_fiber_two_pairs
end UnionClosedBoundary
