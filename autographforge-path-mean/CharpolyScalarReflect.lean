import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Matrix Polynomial
open scoped BigOperators
namespace CharpolyScalarReflect

theorem reflect {R W : Type*} [CommRing R] [IsDomain R] [Infinite R]
    [Fintype W] [DecidableEq W] (M : Matrix W W R) (s : R) :
    (Matrix.scalar W s-M).charpoly=(-1: R[X])^Fintype.card W * M.charpoly.comp (C s-X) := by
  apply Polynomial.funext
  intro t
  simp only [eval_charpoly,eval_mul,eval_pow,eval_neg,eval_one,eval_comp,eval_sub,eval_C,eval_X]
  have e : Matrix.scalar W t-(Matrix.scalar W s-M) =
      -(Matrix.scalar W (s-t)-M) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
    by_cases h : i=j
    · simp only [if_pos h]
      ring
    · simp [h]
  rw [e,Matrix.det_neg]

#print axioms reflect
end CharpolyScalarReflect
