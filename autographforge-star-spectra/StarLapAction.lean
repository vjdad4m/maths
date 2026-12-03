import StarCoordinates

open Finset Matrix SimpleGraph StarCoordinates Polynomial
open scoped BigOperators

namespace StarMatrixPolynomials
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

noncomputable def starDegree {m : ℕ} : V m → ℝ
  | none => (m:ℝ)+1
  | some _ => 1

noncomputable def starLap (m : ℕ) : Matrix (V m) (V m) ℝ :=
  Matrix.diagonal (starDegree (m:=m)) - (graph m).adjMatrix ℝ

private theorem lap_none {m : ℕ} (f : Space m) :
    (starLap m).mulVec f none=((m:ℝ)+1)*(f none-avg f) := by
  rw [starLap,Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,adj_none,←avg_mul]
  change ((m:ℝ)+1)*f none-((m:ℝ)+1)*avg f=((m:ℝ)+1)*(f none-avg f)
  ring

private theorem lap_some {m : ℕ} (f : Space m) (j : Fin (m+1)) :
    (starLap m).mulVec f (some j)=f (some j)-f none := by
  rw [starLap,Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,adj_some]
  exact congrArg (·-f none) (one_mul _)

private theorem avg_lap {m : ℕ} (f : Space m) :
    avg ((starLap m).mulVec f)=avg f-f none := by
  have e := avg_mul ((starLap m).mulVec f)
  have s : (∑ i : Fin (m+1),(starLap m).mulVec f (some i))=
      ((m:ℝ)+1)*avg f-((m:ℝ)+1)*f none := by
    simp only [lap_some,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [avg_mul]
  rw [s] at e
  exact mul_left_cancel₀ (show ((m:ℝ)+1)≠0 by positivity) (by linarith)

theorem lap_coordinates {m : ℕ} (f : Space m) :
    splitFn ((starLap m).mulVec f) =
      ((fun j=>if j=0 then ((m:ℝ)+1)*((splitFn f).1 0-(splitFn f).1 1)
        else (splitFn f).1 1-(splitFn f).1 0),(splitFn f).2) := by
  apply Prod.ext
  · funext j
    fin_cases j
    · change (starLap m).mulVec f none=((m:ℝ)+1)*(f none-avg f)
      exact lap_none f
    · change avg ((starLap m).mulVec f)=avg f-f none
      exact avg_lap f
  · funext i
    change (starLap m).mulVec f (some i.succ)-avg ((starLap m).mulVec f)=
      f (some i.succ)-avg f
    rw [lap_some,avg_lap]
    ring

#print axioms lap_coordinates
end StarMatrixPolynomials
