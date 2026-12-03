import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic

open SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def componentBand (C : G.ConnectedComponent) : ℕ :=
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  (Fintype.equivFin G.ConnectedComponent C).val

theorem componentBand_injective : Function.Injective (componentBand G) := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  intro C D h
  exact (Fintype.equivFin G.ConnectedComponent).injective (Fin.ext h)

#print axioms componentBand_injective
end LapComplement
