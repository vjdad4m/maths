import StarLapFactorization
import StarLapIso
import StarCographIso

open Matrix SimpleGraph StarCoordinates Polynomial StarCographIso
namespace StarMatrixPolynomials

/-- Explicit Laplacian spectrum for every nontrivial cograph tree. -/
theorem cograph_tree_lap_factor {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) :
    ∃ m : ℕ, Fintype.card U=m+2 ∧
      (G.lapMatrix ℝ).charpoly=X*(X-C ((m:ℝ)+2))*(X-1)^m := by
  obtain ⟨m,sz,⟨F⟩⟩ := nontrivial_cograph_tree_iso hn tr p4
  have t : (G.lapMatrix ℝ).charpoly = ((graph m).lapMatrix ℝ).charpoly :=
    (@lap_charpoly_iso (V m) U _ _ _ _ (graph m) G _ _ F).symm
  exact ⟨m,sz,t.trans (graphLap_charpoly m)⟩

#print axioms cograph_tree_lap_factor
end StarMatrixPolynomials
