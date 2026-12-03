import PathLapMatrices
import PathSineSpectrum
import CharpolyScalarReflect

open Finset SimpleGraph Matrix Polynomial PathLapMatrices PathSineSpectrum
open scoped BigOperators

namespace PathLapSpectrum
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

noncomputable def lambda (n : ℕ) (j : Fin n) : ℝ := 2-eigen n j

private theorem reflect_factor (a : ℝ) :
    (-1:ℝ[X]) * (X-C a).comp (C 2-X)=X-C (2-a) := by
  simp only [sub_comp,X_comp,C_comp,map_sub]
  ring

theorem shifted_charpoly {n : ℕ} (hn : 2≤n) :
    (Matrix.scalar (Fin n) (2:ℝ)-(pathGraph n).adjMatrix ℝ).charpoly =
      ∏ j : Fin n,(X-C (lambda n j)) := by
  rw [CharpolyScalarReflect.reflect,PathSineSpectrum.charpoly hn,Polynomial.prod_comp]
  have sign : (-1:ℝ[X])^Fintype.card (Fin n)=∏ _j : Fin n, (-1:ℝ[X]) := by
    rw [Finset.prod_const,Finset.card_univ]
  rw [sign,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  exact reflect_factor (eigen n j)

/-- Exact characteristic factorization of the path Laplacian on n+1
vertices, for n≥2. -/
theorem lap_charpoly {n : ℕ} (hn : 2≤n) :
    ((pathGraph (n+1)).lapMatrix ℝ).charpoly =
      X * ∏ j : Fin n, (X-C (lambda n j)) := by
  rw [lap_charpoly_edge,shifted_charpoly hn]

#print axioms shifted_charpoly
#print axioms lap_charpoly
end PathLapSpectrum
