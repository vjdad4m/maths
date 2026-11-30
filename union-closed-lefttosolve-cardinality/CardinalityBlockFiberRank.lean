import CardinalityBlockFiber
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary
open Finset

/-- Once the pattern's size is fixed, each present representative
contributes that size and each absent one contributes its negative
minus one. The block sizes matter only through their sum. -/
theorem blockFiberWeight_rank {n : ℕ} (sizes : Fin n → ℕ) (r : ℕ) (P : Finset (Fin n)) :
    let k : ℤ := ↑(r + ∑ i∈P,sizes i)
    blockFiberWeight sizes r P =
      ((2*(P.card:ℤ))-(n:ℤ))*k - ((n:ℤ)-(P.card:ℤ)) := by
  classical
  let k : ℤ := ↑(r + ∑ i∈P,sizes i)
  let R := (univ : Finset (Fin n))\P
  have rk : R.card=n-P.card := by rw [show R = univ\P by rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have cap : P.card≤n := by simpa using card_le_univ P
  have all : P∪R=(univ:Finset (Fin n)) := union_sdiff_of_subset (subset_univ P)
  have disj : Disjoint P R := Finset.disjoint_left.mpr (fun _ ap ar => (mem_sdiff.mp ar).2 ap)
  change (∑ i : Fin n, if i∈P then k else -(k+1)) =
    ((2*(P.card:ℤ))-(n:ℤ))*k-((n:ℤ)-(P.card:ℤ))
  rw [←all,sum_union disj]
  have yes : (∑ i∈P,if i∈P then k else -(k+1)) = (P.card:ℤ)*k := by
    rw [sum_congr rfl (fun i ip => if_pos ip),sum_const,nsmul_eq_mul]
  have no : (∑ i∈R,if i∈P then k else -(k+1)) = (R.card:ℤ)*(-(k+1)) := by
    rw [sum_congr rfl (fun i ir => if_neg (mem_sdiff.mp ir).2),sum_const,nsmul_eq_mul]
  rw [yes,no,rk, Nat.cast_sub cap]
  ring

#print axioms blockFiberWeight_rank
end UnionClosedBoundary
