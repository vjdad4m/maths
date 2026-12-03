import LapTwinContrast

open Matrix SimpleGraph Polynomial
namespace LapComplement
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem disjoint_edge_of_missing {a b : V} (miss : ¬G.Adj a b) :
    Disjoint G (SimpleGraph.edge a b) := by
  apply disjoint_iff_inf_le.mpr
  intro i j h
  rcases (edge_adj ..).mp h.2 |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (miss h.1)
  · exact False.elim (miss h.1.symm)

/-- Joining nonadjacent twins cannot change the spectral maximum if
that maximum is already greater than their common degree plus two. -/
theorem twin_edge_preserves_lap_max {a b : V} (ne : a≠b)
    (twins : ∀ j,G.Adj a j↔G.Adj b j) (s : ℝ)
    (large : (G.degree a:ℝ)+2<s)
    (mx : IsGreatest {r : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot r} s) :
    IsGreatest {r : ℝ | ((G ⊔ SimpleGraph.edge a b).lapMatrix ℝ).charpoly.IsRoot r} s := by
  have miss : ¬G.Adj a b := fun h=>G.loopless.irrefl b ((twins b).mp h)
  rw [lap_disjoint_sup G (SimpleGraph.edge a b) (disjoint_edge_of_missing G miss),
    lap_single_edge_rank_one ne]
  have sym : (G.lapMatrix ℝ).IsSymm := isHermitian_iff_isSymm.mp
    (G.isHermitian_lapMatrix (R:=ℝ))
  have large' : (G.degree a:ℝ)+(edgeContrast a b ⬝ᵥ edgeContrast a b)<s := by
    rw [edge_contrast_norm ne]
    exact large
  exact rank_one_preserves_greatest (G.lapMatrix ℝ) sym _ _ _ (twin_contrast_mulVec G ne twins) large' mx

#print axioms twin_edge_preserves_lap_max
end LapComplement
