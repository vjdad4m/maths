import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MaximumMatchingAugment.CubicRationalLaplacian
open SimpleGraph Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rational_eigenvalue_is_integer (M : Matrix V V ℤ) (r : ℚ)
    (eig : Module.End.HasEigenvalue ((M.map (algebraMap ℤ ℝ)).mulVecLin) (r:ℝ)) :
    ∃ z : ℤ,(z:ℚ)=r := by
  have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp eig
  rw [Matrix.charpoly_mulVecLin,Matrix.charpoly_map] at root
  have evalR : aeval (r:ℝ) M.charpoly=0 := by
    rw [←eval_map_algebraMap]
    exact root
  have compat : (algebraMap ℤ ℝ)=(Rat.castHom ℝ).comp (algebraMap ℤ ℚ) := by
    exact Subsingleton.elim _ _
  have lift := map_aeval_eq_aeval_map
    (φ:=RingHom.id ℤ) (ψ:=Rat.castHom ℝ) (by rwa [RingHom.comp_id]) M.charpoly r
  have rat : aeval r M.charpoly=0 := by
    apply Rat.cast_injective (α:=ℝ)
    simpa [evalR] using lift
  obtain ⟨z,e,_⟩ := exists_integer_of_is_root_of_monic M.charpoly_monic rat
  exact ⟨z,e.symm⟩

private theorem int_map_lap (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℤ).map (algebraMap ℤ ℝ)=G.lapMatrix ℝ := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.map_apply,SimpleGraph.lapMatrix,Matrix.sub_apply,map_sub,SimpleGraph.degMatrix,
    Matrix.diagonal_apply,SimpleGraph.adjMatrix, Matrix.of_apply]
  by_cases e : a=b <;> by_cases q : G.Adj a b <;> simp [e,q]

theorem no_lap_eigen_nine_halves (G : SimpleGraph V) [DecidableRel G.Adj] :
    ¬Module.End.HasEigenvalue ((G.lapMatrix ℝ).mulVecLin) (9/2:ℝ) := by
  intro e
  have ev : Module.End.HasEigenvalue (((G.lapMatrix ℤ).map (algebraMap ℤ ℝ)).mulVecLin) ((9/2:ℚ):ℝ) := by
    rw [int_map_lap]
    convert e using 1; norm_num
  obtain ⟨z,h⟩ := rational_eigenvalue_is_integer (G.lapMatrix ℤ) (9/2) ev
  have h' : (z:ℚ)*2=9 := by rw [h]; norm_num
  have h'' : z*2=9 := by exact_mod_cast h'
  omega

theorem row5133 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (eig : Module.End.HasEigenvalue ((G.lapMatrix ℝ).mulVecLin) lam)
    (eq : 3*(G.maxDegree:ℝ)=2*lam) : ¬ G.IsRegularOfDegree 3 := by
  intro c
  rw [c.maxDegree_eq] at eq
  norm_num at eq
  have h : lam=9/2 := by linarith
  rw [h] at eig
  exact no_lap_eigen_nine_halves G eig

#print axioms rational_eigenvalue_is_integer
#print axioms row5133
end MaximumMatchingAugment.CubicRationalLaplacian
