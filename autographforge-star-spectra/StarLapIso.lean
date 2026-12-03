import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Matrix SimpleGraph
namespace StarMatrixPolynomials
set_option linter.unusedSimpArgs false

theorem lap_charpoly_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (F : G ≃g H) : (G.lapMatrix ℝ).charpoly=(H.lapMatrix ℝ).charpoly := by
  have e : Matrix.reindex F.toEquiv F.toEquiv (G.lapMatrix ℝ)=H.lapMatrix ℝ := by
    ext a b
    have h : G.Adj (F.symm a) (F.symm b) ↔ H.Adj a b := F.symm.map_rel_iff
    have q : F.symm a=F.symm b ↔ a=b := F.symm.injective.eq_iff
    have z : G.degree (F.symm a)=H.degree a := F.symm.degree_eq a
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix,Matrix.sub_apply,Matrix.diagonal_apply,SimpleGraph.adjMatrix_apply]
    change (if F.symm a=F.symm b then (G.degree (F.symm a):ℝ) else 0) -
        (if G.Adj (F.symm a) (F.symm b) then 1 else 0) =
      (if a=b then (H.degree a:ℝ) else 0) - (if H.Adj a b then 1 else 0)
    by_cases d : a=b
    · subst b
      by_cases ha : H.Adj a a <;> simp only [if_pos rfl,if_true,h,z,ha,if_false]
    · have t : F.symm a≠F.symm b := fun c=>d (q.mp c)
      by_cases ha : H.Adj a b <;> simp only [if_neg d,if_neg t,h,ha,if_true,if_false]
  rw [←e,Matrix.charpoly_reindex]

#print axioms lap_charpoly_iso
end StarMatrixPolynomials
