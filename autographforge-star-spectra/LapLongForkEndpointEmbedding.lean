import LapContainsLongFork
import LapLongForkIndexClasses
import LapLongForkEndpointNonzero

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem no_extra_at_long_fork_endpoint (e : Fin 6 ↪ V)
    (edges : ∀ i j,longFork.Adj i j → G.Adj (e i) (e j))
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤longForkEndpoint) :
    ¬ ((∃ (i j : Fin 6), ¬longFork.Adj i j ∧ G.Adj (e i) (e j) ∧
          longForkVec longForkEndpoint i≠longForkVec longForkEndpoint j) ∨
      (∃ (i : Fin 6) (v : V), (∀ j,e j≠v) ∧ G.Adj (e i) v ∧ longForkVec longForkEndpoint i≠0)) := by
  intro extra
  have b := rayleigh_strict_subgraph longFork G e edges _ bound (longForkVec longForkEndpoint) extra
  rw [long_fork_eigen_action longForkEndpoint_spec.2.2,dotProduct_smul] at b
  exact lt_irrefl _ b

theorem connected_lap_endpoint_long_fork_embedding (con : G.Connected)
    (max : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} longForkEndpoint) :
    ∃ e : Fin 6 ↪ V, Function.Surjective e ∧
      (∀ i j,longFork.Adj i j → G.Adj (e i) (e j)) ∧
      (∀ i j, G.Adj (e i) (e j) → ¬longFork.Adj i j →
        (SimpleGraph.edge (1:Fin 6) 2).Adj i j) := by
  classical
  obtain ⟨e,he⟩ := connected_lap_endpoint_contains_long_fork G con max
  have no := no_extra_at_long_fork_endpoint G e he (fun a h=>max.2 h)
  have closed (i : Fin 6) (v : V) (adj : G.Adj (e i) v) : v∈Set.range e := by
    by_contra! h
    exact no (Or.inr ⟨i,v,(fun j q=>h ⟨j,q⟩),adj,long_fork_endpoint_nonzero i⟩)
  have sur : Function.Surjective e := by
    intro v
    have reach := (G.reachable_iff_reflTransGen (e 0) v).mp (con (e 0) v)
    induction reach with
    | refl => exact ⟨0,rfl⟩
    | tail _ adj ih =>
      obtain ⟨i,hi⟩ := ih
      exact closed i _ (hi ▸ adj)
  refine ⟨e,sur,he,fun i j adj other=>?_⟩
  apply long_fork_equal_distinct_coordinates (fun h=>adj.ne (congrArg e h))
  by_contra! h
  exact no (Or.inl ⟨i,j,other,adj,h⟩)

#print axioms connected_lap_endpoint_long_fork_embedding
end LapComplement
