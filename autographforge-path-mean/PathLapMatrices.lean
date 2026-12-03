import PathIncidenceProducts
import Mathlib.Combinatorics.SimpleGraph.Hasse

open Finset Matrix SimpleGraph
open scoped BigOperators

namespace PathLapMatrices
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

instance pathDec (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

private theorem cast_degree (n : ℕ) (u : Fin (n+1)) :
    ((pathGraph (n+1)).degree u:ℝ) =
      (if u.val<n then 1 else 0)+(if 0<u.val then 1 else 0) := by
  rw [degree_eq_sum_if_adj]
  simp only [pathGraph_adj]
  have distrib (j : Fin (n+1)) :
      (if u.val+1=j.val ∨ j.val+1=u.val then (1:ℝ) else 0) =
      (if u.val+1=j.val then 1 else 0)+(if j.val+1=u.val then 1 else 0) := by
    by_cases a : u.val+1=j.val <;> by_cases b : j.val+1=u.val
    · omega
    · simp [a,b]
    · simp [a,b]
    · simp [a,b]
  simp_rw [distrib,sum_add_distrib]
  have left : (∑ j : Fin (n+1),if u.val+1=j.val then (1:ℝ) else 0) =
      if u.val<n then 1 else 0 := by
    split
    · next e =>
      let v : Fin (n+1) := ⟨u.val+1,by omega⟩
      rw [sum_eq_single v]
      · simp [v]
      · intro b _ h
        have r : u.val+1≠b.val := fun e => h (Fin.ext e.symm)
        simp [r]
      · simp
    · next e =>
      exact sum_eq_zero (fun b _ => if_neg (by have q := b.isLt; omega))
  have right : (∑ j : Fin (n+1),if j.val+1=u.val then (1:ℝ) else 0) =
      if 0<u.val then 1 else 0 := by
    split
    · next e =>
      let v : Fin (n+1) := ⟨u.val-1,by have q:=u.isLt; omega⟩
      rw [sum_eq_single v]
      · have r : v.val+1=u.val := by change u.val-1+1=u.val; omega
        simp [r]
      · intro b _ h
        have r : b.val+1≠u.val := by
          intro eq
          apply h
          apply Fin.ext
          change b.val=u.val-1
          omega
        simp [r]
      · simp
    · next e =>
      exact sum_eq_zero (fun b _ => if_neg (by omega))
  rw [left,right]

theorem lap_factor (n : ℕ) : (pathGraph (n+1)).lapMatrix ℝ =
    PathIncidenceProducts.B n * (PathIncidenceProducts.B n)ᵀ := by
  ext u v
  rw [PathIncidenceProducts.lap_product_apply]
  simp only [SimpleGraph.lapMatrix,degMatrix,Matrix.sub_apply,Matrix.diagonal_apply,
    adjMatrix_apply,pathGraph_adj]
  by_cases h : u=v
  · subst v
    simp [cast_degree]
  · simp [h]

theorem gram_factor (n : ℕ) : (PathIncidenceProducts.B n)ᵀ * PathIncidenceProducts.B n =
    Matrix.scalar (Fin n) (2:ℝ)-(pathGraph n).adjMatrix ℝ := by
  ext u v
  simp [PathIncidenceProducts.gram_apply,Matrix.sub_apply,Matrix.scalar_apply,
    Matrix.diagonal_apply,adjMatrix_apply,pathGraph_adj]

/-- The nonzero spectrum of P(n+1)'s Laplacian is the spectrum of
the scalar 2 minus the adjacency matrix of the smaller path P(n). -/
theorem lap_charpoly_edge (n : ℕ) :
    ((pathGraph (n+1)).lapMatrix ℝ).charpoly =
      Polynomial.X*(Matrix.scalar (Fin n) (2:ℝ)-(pathGraph n).adjMatrix ℝ).charpoly := by
  rw [lap_factor]
  have w := Matrix.charpoly_mul_comm_of_le (PathIncidenceProducts.B n)
    (PathIncidenceProducts.B n)ᵀ (by simp)
  simpa only [Fintype.card_fin,Nat.add_sub_cancel_left,pow_one,gram_factor] using w

#print axioms lap_factor
#print axioms gram_factor
#print axioms lap_charpoly_edge
end PathLapMatrices
