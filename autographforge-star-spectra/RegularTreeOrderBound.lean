import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem regular_tree_card_le_two (tr : G.IsTree) {d : ℕ} (reg : G.IsRegularOfDegree d) :
    Fintype.card V≤2 := by
  classical
  have E := tr.card_edgeFinset
  have degrees := G.sum_degrees_eq_twice_card_edges
  have const : (∑ i : V,G.degree i)=Fintype.card V*d := by simp only [show ∀ i,G.degree i=d from reg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; rfl
  rw [const] at degrees
  by_contra! h
  by_cases q : d≤1
  · have cases : d=0 ∨ d=1 := by omega
    rcases cases with rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one] at degrees <;> omega
  · have q' : 2≤d := by omega
    have low := Nat.mul_le_mul_left (Fintype.card V) q'
    omega

#print axioms regular_tree_card_le_two
end LapComplement
