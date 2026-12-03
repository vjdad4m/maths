import ConnectedAdjacencyNormalize
import BipartiteTwoModeEquality
import BipartiteTwoModeImprovement

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem three_colorable_lap_radius_lower [Nonempty V] (col : G.Colorable 3)
    {r s : ℝ} (ar : (G.adjMatrix ℝ).charpoly.IsRoot r)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s) :
    (3/2)*|r|≤s := by
  obtain ⟨c⟩ := col
  have q := colorable_bound_abs_root G c (by decide : 1<3) r s ar ub
  norm_num at q
  linarith only [q]

theorem four_colorable_lap_radius_lower [Nonempty V] (col : G.Colorable 4)
    {r s : ℝ} (ar : (G.adjMatrix ℝ).charpoly.IsRoot r)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s) :
    (4/3)*|r|≤s := by
  obtain ⟨c⟩ := col
  have q := colorable_bound_abs_root G c (by decide : 1<4) r s ar ub
  norm_num at q
  linarith only [q]

/-- Every connected bipartite graph with an edge has a normalized Perron
mode for the strengthened bound and its exact equality criterion. -/
theorem connected_bipartite_two_mode_radius (con : G.Connected) (c : G.Coloring (Fin 2))
    {u v : V} (uv : G.Adj u v) :
    ∃ (a : ℝ) (x : V→ℝ), (G.adjMatrix ℝ).charpoly.IsRoot a ∧
      (∀ r : ℝ,(G.adjMatrix ℝ).charpoly.IsRoot r → |r|≤a) ∧
      ((∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤
        modeDegree G x+Real.sqrt (a^2+(modeDegreeImbalance G c x)^2)) ↔
        (∀ i j,c i=c j → G.degree i=G.degree j)) := by
  obtain ⟨a,ma,ap,x,xp,xn,ax⟩ := connected_normalized_radius_mode G con uv
  refine ⟨a,x,ma.1,(adjacency_peak_is_radius G a ma).2,?_⟩
  constructor
  · intro ub
    exact bipartite_two_mode_eq_degree_classes G c x a ap (fun i=>(xp i).ne') xn ax ub
  · intro reg t ht
    exact (bipartite_two_mode_semiregular_greatest G c x a ap xp xn ax reg).2 ht

#print axioms four_colorable_lap_radius_lower
#print axioms connected_bipartite_two_mode_radius
end LapComplement
