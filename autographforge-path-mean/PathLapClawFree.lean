import PathLapAllOrders
import StarLapIso
import ClawFreeTreePath

open Matrix SimpleGraph Polynomial ClawFreeTree PathLapMatrices PathLapSpectrum
namespace PathLapClawFree

/-- The full path Laplacian spectrum transports to all nonempty claw-free trees. -/
theorem exact_tree {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (tr : G.IsTree) (cl : ClawFreeTree.ClawFree G) :
    ∃ n : ℕ, Fintype.card U=n+1 ∧
      (G.lapMatrix ℝ).charpoly=X * ∏ j : Fin n, (X-C (lambda n j)) := by
  obtain ⟨n,sz,⟨F⟩⟩ := claw_free_tree_path G tr cl
  have t : (G.lapMatrix ℝ).charpoly = ((pathGraph (n+1)).lapMatrix ℝ).charpoly :=
    (@StarMatrixPolynomials.lap_charpoly_iso (Fin (n+1)) U _ _ _ _ (pathGraph (n+1)) G _ _ F).symm
  exact ⟨n,sz.symm,t.trans (PathLapAllOrders.lap_charpoly n)⟩

#print axioms exact_tree
end PathLapClawFree
