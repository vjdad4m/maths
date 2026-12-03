import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def colorSign (c : V→Fin 2) (i : V) : ℝ := if c i=0 then 1 else -1

theorem colorSign_sq (c : V→Fin 2) (i : V) : colorSign c i * colorSign c i=1 := by
  unfold colorSign
  split <;> norm_num

theorem colorSign_adjacency (c : G.Coloring (Fin 2)) {i j : V} (ij : G.Adj i j) :
    colorSign c j = - colorSign c i := by
  have ne := c.valid ij
  have pair : c i=0 ∧ c j=1 ∨ c i=1 ∧ c j=0 := by
    have H (v : Fin 2) : v=0 ∨ v=1 := by fin_cases v <;> decide
    rcases H (c i) with h|h <;> rcases H (c j) with k|k <;> simp_all
  rcases pair with ⟨h,k⟩|⟨h,k⟩ <;> norm_num [colorSign,h,k]

#print axioms colorSign_adjacency
end LapComplement
