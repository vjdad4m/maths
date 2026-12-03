import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic

open Finset Matrix Polynomial SimpleGraph
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def degreeVec (c : V) (i : V) : ℝ :=
  if i=c then (G.degree c:ℝ) else if G.Adj c i then -1 else 0

noncomputable def degreeWeight (c i j : V) : ℝ :=
  if G.Adj i j then (degreeVec G c i-degreeVec G c j)^2 else 0

theorem norm_degreeVec (c : V) :
    degreeVec G c ⬝ᵥ degreeVec G c=(G.degree c:ℝ)^2+G.degree c := by
  let d : ℝ := G.degree c
  let f := degreeVec G c
  change f ⬝ᵥ f=d^2+d
  have sq (i : V) : f i*f i=(if i=c then d^2 else 0)+(if G.Adj c i then 1 else 0) := by
    by_cases h : i=c
    · subst i
      simp [f,degreeVec,pow_two,d]
    · by_cases j : G.Adj c i <;> simp [f,degreeVec,h,j]
  simp only [dotProduct,sq,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [←degree_eq_sum_if_adj]
 

theorem degreeWeight_symm (c i : V) : degreeWeight G c i c=degreeWeight G c c i := by
  by_cases e : G.Adj i c
  · simp only [degreeWeight,e,e.symm,if_true]
    ring
  · have h : ¬G.Adj c i := fun j=>e j.symm
    simp [degreeWeight,e,h]

theorem degreeWeight_row (c : V) :
    (∑ i,degreeWeight G c c i)=(G.degree c:ℝ)*((G.degree c:ℝ)+1)^2 := by
  have wr (i : V) : degreeWeight G c c i=if G.Adj c i then ((G.degree c:ℝ)+1)^2 else 0 := by
    by_cases e : G.Adj c i
    · simp [degreeWeight,e,degreeVec,e.ne.symm]
    · simp [degreeWeight,e]
  simp only [wr]
  rw [degree_eq_sum_if_adj (R:=ℝ) (G:=G) c,Finset.sum_mul]
  exact sum_congr rfl fun i _=>by by_cases h : G.Adj c i <;> simp [h]

#print axioms norm_degreeVec
#print axioms degreeWeight_row
end LapComplement
