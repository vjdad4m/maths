import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Star

open Matrix SimpleGraph

namespace StarLapDegrees
abbrev Vertex (m : ℕ) := Option (Fin (m+1))

theorem center (m : ℕ) : (starGraph (none : Vertex m)).degree none=m+1 := by
  have k := degree_starGraph_center (r:=(none : Vertex m))
  rw [Fintype.card_option,Fintype.card_fin] at k
  omega

theorem leaf (m : ℕ) (i : Fin (m+1)) : (starGraph (none : Vertex m)).degree (some i)=1 :=
  degree_starGraph_of_ne_center (r:=(none : Vertex m)) (Option.some_ne_none i)

theorem lap_diagonal (m : ℕ) :
    (starGraph (none : Vertex m)).lapMatrix ℝ =
    Matrix.diagonal (fun v : Vertex m => match v with | none => (m:ℝ)+1 | some _ => 1)
      - (starGraph (none : Vertex m)).adjMatrix ℝ := by
  rw [SimpleGraph.lapMatrix,SimpleGraph.degMatrix]
  congr 2
  funext v
  cases v with
  | none => simp only [center,Nat.cast_add,Nat.cast_one]
  | some i => simp only [leaf,Nat.cast_one]

#print axioms lap_diagonal
end StarLapDegrees
