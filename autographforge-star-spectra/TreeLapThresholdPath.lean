import LapFourConnected
import LapDegreeThreshold
import PathDegreeTwo

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2300000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Among finite trees, paths are exactly those with every Laplacian
eigenvalue strictly below four. A singleton counts as a path. -/
theorem tree_lap_lt_four_iff_path (tr : G.IsTree) :
    (∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) ↔
      ∃ n : ℕ, Nonempty (pathGraph (n+1) ≃g G) := by
  constructor
  · intro h
    obtain ⟨n,_,e⟩ := ClawFreeTree.claw_free_tree_path G tr (row5029 G h).2
    exact ⟨n,e⟩
  · rintro ⟨n,⟨F⟩⟩
    apply (tree_lap_lt_four_iff G tr).mpr
    intro x
    letI : DecidableRel (pathGraph (n+1)).Adj :=
      fun a b => decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm
    let i := F.symm x
    have cap := path_degree_le_two (n+1) i
    exact (F.symm.degree_eq x) ▸ cap

#print axioms tree_lap_lt_four_iff_path
end LapComplement
