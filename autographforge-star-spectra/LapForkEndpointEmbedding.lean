import LapConnectedSharpGap
import LapRayleighStrictSubgraph
import LapForkEndpointCoordinates

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem no_extra_at_fork_endpoint (e : Fin 5 ↪ V)
    (edges : ∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j))
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤forkEndpoint) :
    ¬ ((∃ (i j : Fin 5), ¬forkGraph.Adj i j ∧ G.Adj (e i) (e j) ∧
          forkEigenVec forkEndpoint i≠forkEigenVec forkEndpoint j) ∨
      (∃ (i : Fin 5) (v : V), (∀ j,e j≠v) ∧ G.Adj (e i) v ∧ forkEigenVec forkEndpoint i≠0)) := by
  intro extra
  have b := rayleigh_strict_subgraph forkGraph G e edges _ bound (forkEigenVec forkEndpoint) extra
  rw [fork_eigen_action forkEndpoint_spec.2.2,dotProduct_smul] at b
  exact lt_irrefl _ b

theorem connected_lap_endpoint_fork (con : G.Connected)
    (max : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} forkEndpoint) :
    ∃ e : Fin 5 ↪ V, Function.Surjective e ∧
      (∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j)) ∧
      (∀ i j, G.Adj (e i) (e j) → ¬forkGraph.Adj i j →
        forkEigenVec forkEndpoint i=forkEigenVec forkEndpoint j) := by
  classical
  have gt : 4<forkEndpoint := by linarith only [forkEndpoint_spec.1]
  have size : 5≤Fintype.card V := by
    have le := root_le_order G max.1
    by_contra! h
    have hc : (Fintype.card V:ℝ)≤4 := by exact_mod_cast (show Fintype.card V≤4 by omega)
    linarith only [le,hc,gt]
  have high : ∃ c,2<G.degree c := by
    by_contra! all
    exact (not_le_of_gt gt) (lapRoot_le_four G all forkEndpoint max.1)
  obtain ⟨c,hc⟩ := high
  have dc : G.degree c=3 := by
    by_contra q
    have hd : (4:ℝ)≤G.degree c := by exact_mod_cast (show 4≤G.degree c by omega)
    have r := degree_succ_le_lap_bound G c (by omega) _ (fun a h=>max.2 h)
    linarith only [r,hd,forkEndpoint_spec.2.1]
  obtain ⟨e,he⟩ := has_fork_of_connected_degree_three G con size c dc
  have forbidden := no_extra_at_fork_endpoint G e he (fun a h=>max.2 h)
  have closed (i : Fin 5) (v : V) (adj : G.Adj (e i) v) : v∈Set.range e := by
    by_contra! h
    exact forbidden (Or.inr ⟨i,v,(fun j q=>h ⟨j,q⟩),adj,fork_endpoint_vec_ne_zero i⟩)
  have sur : Function.Surjective e := by
    intro v
    have reach := (G.reachable_iff_reflTransGen (e 0) v).mp (con (e 0) v)
    induction reach with
    | refl => exact ⟨0,rfl⟩
    | tail _ adj ih =>
      obtain ⟨i,hi⟩ := ih
      exact closed i _ (hi ▸ adj)
  refine ⟨e,sur,he,fun i j adj other=>?_⟩
  by_contra! h
  exact forbidden (Or.inl ⟨i,j,other,adj,h⟩)

#print axioms connected_lap_endpoint_fork
end LapComplement
