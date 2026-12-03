import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic

open Finset Matrix SimpleGraph
open scoped BigOperators

namespace StarCoordinates
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

abbrev V (m : ℕ) := Option (Fin (m+1))
abbrev Space (m : ℕ) := V m→ℝ
abbrev Coords (m : ℕ) := (Fin 2→ℝ) × (Fin m→ℝ)
abbrev graph (m : ℕ) : SimpleGraph (V m) := starGraph none

noncomputable def avg {m : ℕ} (f : Space m) : ℝ :=
  (∑ i : Fin (m+1),f (some i))/((m:ℝ)+1)

noncomputable def splitFn {m : ℕ} (f : Space m) : Coords m :=
  ((fun j=>if j=0 then f none else avg f),fun i=>f (some i.succ)-avg f)

noncomputable def mergeFn {m : ℕ} (p : Coords m) : Space m
  | none => p.1 0
  | some i => Fin.cases (p.1 1-∑ j,p.2 j) (fun j=>p.1 1+p.2 j) i

theorem avg_mul {m : ℕ} (f : Space m) : ((m:ℝ)+1)*avg f=∑ i : Fin (m+1),f (some i) := by
  unfold avg
  have d : ((m:ℝ)+1)≠0 := by positivity
  field_simp

theorem merge_split {m : ℕ} (f : Space m) : mergeFn (splitFn f)=f := by
  funext v
  cases v with
  | none => simp [mergeFn,splitFn]
  | some i =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [mergeFn,Fin.cases_zero,splitFn,if_neg (by decide : (1 : Fin 2)≠0)]
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have z := avg_mul f
      rw [Fin.sum_univ_succ] at z
      linarith
    · simp [mergeFn,splitFn]

theorem avg_merge {m : ℕ} (p : Coords m) : avg (mergeFn p)=p.1 1 := by
  have w := avg_mul (mergeFn p)
  rw [Fin.sum_univ_succ] at w
  simp only [mergeFn,Fin.cases_zero,Fin.cases_succ] at w
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
  have s : ((m:ℝ)+1)*(avg (mergeFn p)-p.1 1)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp s).resolve_left (by positivity))

theorem split_merge {m : ℕ} (p : Coords m) : splitFn (mergeFn p)=p := by
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [splitFn,mergeFn,avg_merge]
  · funext i
    simp [splitFn,mergeFn,avg_merge]

private theorem avg_add {m : ℕ} (f g : Space m) :
    avg (f+g)=avg f+avg g := by
  simp only [avg,Pi.add_apply,sum_add_distrib]
  ring

private theorem avg_smul {m : ℕ} (r : ℝ) (f : Space m) :
    avg (r • f)=r*avg f := by
  simp only [avg,Pi.smul_apply,smul_eq_mul,←mul_sum]
  ring

noncomputable def coordinates (m : ℕ) : Space m≃ₗ[ℝ] Coords m where
  toFun := splitFn
  invFun := mergeFn
  left_inv := merge_split
  right_inv := split_merge
  map_add' := by
    intro f g
    apply Prod.ext
    · funext j
      fin_cases j <;> simp [splitFn,avg_add]
    · funext j
      simp [splitFn,avg_add]
      ring
  map_smul' := by
    intro a f
    apply Prod.ext
    · funext j
      fin_cases j <;> simp [splitFn,avg_smul]
    · funext j
      simp [splitFn,avg_smul]
      ring

theorem adj_none {m : ℕ} (f : Space m) :
    ((graph m).adjMatrix ℝ).mulVec f none=∑ i : Fin (m+1),f (some i) := by
  simp [Matrix.mulVec,dotProduct,SimpleGraph.adjMatrix_apply,Fintype.sum_option,starGraph_adj]

theorem adj_some {m : ℕ} (f : Space m) (i : Fin (m+1)) :
    ((graph m).adjMatrix ℝ).mulVec f (some i)=f none := by
  simp [Matrix.mulVec,dotProduct,SimpleGraph.adjMatrix_apply,Fintype.sum_option,starGraph_adj]

theorem avg_adj {m : ℕ} (f : Space m) :
    avg (((graph m).adjMatrix ℝ).mulVec f)=f none := by
  have e := avg_mul (((graph m).adjMatrix ℝ).mulVec f)
  simp only [adj_some,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at e
  exact mul_left_cancel₀ (show ((m:ℝ)+1)≠0 by positivity) e

/-- In the center/leaf-mean coordinates, the adjacency matrix has one
two-dimensional block and vanishes on leaf fluctuations. -/
theorem adjacency_coordinates {m : ℕ} (f : Space m) :
    splitFn (((graph m).adjMatrix ℝ).mulVec f) =
      ((fun j=>if j=0 then ((m:ℝ)+1)*(splitFn f).1 1 else (splitFn f).1 0),0) := by
  apply Prod.ext
  · funext j
    fin_cases j
    · change ((graph m).adjMatrix ℝ).mulVec f none=((m:ℝ)+1)*avg f
      rw [adj_none,avg_mul]
    · change avg (((graph m).adjMatrix ℝ).mulVec f)=f none
      exact avg_adj f
  · funext j
    change ((graph m).adjMatrix ℝ).mulVec f (some j.succ)-avg (((graph m).adjMatrix ℝ).mulVec f)=0
    rw [adj_some,avg_adj,sub_self]

#print axioms coordinates
#print axioms adjacency_coordinates
end StarCoordinates
