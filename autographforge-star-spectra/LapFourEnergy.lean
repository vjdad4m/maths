import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic

open Finset Matrix SimpleGraph
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def plusEnergy (f : V→ℝ) : ℝ :=
  (∑ i,∑ j,if G.Adj i j then (f i+f j)^2 else 0)/2

noncomputable def defectEnergy (f : V→ℝ) : ℝ :=
  ∑ i, 2*(2-(G.degree i:ℝ))*(f i)^2

private theorem pair_energy (f : V→ℝ) :
    (∑ i,∑ j,if G.Adj i j then (f i+f j)^2+(f i-f j)^2 else 0)
      = 4*(∑ i,(G.degree i:ℝ)*(f i)^2) := by
  have split (i j : V) :
      (if G.Adj i j then (f i+f j)^2+(f i-f j)^2 else 0) =
      (if G.Adj i j then 2*(f i)^2 else 0)+(if G.Adj i j then 2*(f j)^2 else 0) := by
    by_cases h : G.Adj i j
    · simp [h]
      ring
    · simp [h]
  simp only [split,sum_add_distrib]
  have sym : (∑ i,∑ j,if G.Adj i j then 2*(f j)^2 else 0) =
      ∑ i,∑ j,if G.Adj i j then 2*(f i)^2 else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>if_congr (adj_comm G _ _) rfl rfl
  rw [sym]
  have row (i : V) : (∑ j,if G.Adj i j then 2*(f i)^2 else 0)=
      2*((G.degree i:ℝ)*(f i)^2) := by
    rw [degree_eq_sum_if_adj (R:=ℝ) (G:=G),Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun j _=>by by_cases h : G.Adj i j <;> simp [h]
  simp only [row,←Finset.mul_sum]
  ring

theorem four_energy_split (f : V→ℝ) :
    4*(f ⬝ᵥ f)-f ⬝ᵥ ((G.lapMatrix ℝ) *ᵥ f) =
      plusEnergy G f+defectEnergy G f := by
  rw [←Matrix.toLinearMap₂'_apply',G.lapMatrix_toLinearMap₂' ℝ]
  have h := pair_energy G f
  have cnt :
      (∑ i,∑ j,if G.Adj i j then (f i+f j)^2 else 0)+
        (∑ i,∑ j,if G.Adj i j then (f i-f j)^2 else 0) =
          ∑ i,∑ j,if G.Adj i j then (f i+f j)^2+(f i-f j)^2 else 0 := by
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases e : G.Adj i j <;> simp [e]
  rw [h] at cnt
  have df : defectEnergy G f=4*(f ⬝ᵥ f)-2*(∑ i,(G.degree i:ℝ)*(f i)^2) := by
    simp only [defectEnergy,dotProduct,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  unfold plusEnergy
  rw [df]
  linarith only [cnt]

#print axioms four_energy_split
end LapComplement
