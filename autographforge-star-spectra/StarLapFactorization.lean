import StarMatrixPolynomials
import StarLapDegrees

open Finset Matrix SimpleGraph StarCoordinates Polynomial
open scoped BigOperators

namespace StarMatrixPolynomials
set_option maxHeartbeats 1500000

theorem graphLap (m : ℕ) : (graph m).lapMatrix ℝ=starLap m :=
  StarLapDegrees.lap_diagonal m

theorem graphLap_charpoly (m : ℕ) :
    ((graph m).lapMatrix ℝ).charpoly=X*(X-C ((m:ℝ)+2))*(X-1)^m := by
  rw [graphLap,laplacian_charpoly]


#print axioms graphLap_charpoly
end StarMatrixPolynomials
