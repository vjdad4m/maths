import LapLongForkEndpointEmbedding
import LapPairedLongForkMaximum
import StarLapIso

open Matrix Polynomial SimpleGraph
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem connected_lap_second_endpoint_iso (con : G.Connected)
    (max : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} longForkEndpoint) :
    Nonempty (longFork ≃g G) ∨ Nonempty (pairedLongFork ≃g G) := by
  obtain ⟨e,sur,he,other⟩ := connected_lap_endpoint_long_fork_embedding G con max
  let f : Fin 6 ≃ V := Equiv.ofBijective e ⟨e.injective,sur⟩
  by_cases paired : G.Adj (e 1) (e 2)
  · refine Or.inr ⟨⟨f,?_⟩⟩
    intro i j
    change G.Adj (e i) (e j) ↔ longFork.Adj i j ∨ (SimpleGraph.edge (1:Fin 6) 2).Adj i j
    constructor
    · intro adj
      by_cases existsAlready : longFork.Adj i j
      · exact Or.inl existsAlready
      · exact Or.inr (other i j adj existsAlready)
    · rintro (adj|pair)
      · exact he i j adj
      · rcases (edge_adj ..).mp pair |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact paired
        · exact paired.symm
  · refine Or.inl ⟨⟨f,?_⟩⟩
    intro i j
    change G.Adj (e i) (e j) ↔ longFork.Adj i j
    refine ⟨fun adj=>?_,he i j⟩
    by_contra no
    rcases (edge_adj ..).mp (other i j adj no) |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact paired adj
    · exact paired adj.symm

theorem connected_lap_second_endpoint_iff (con : G.Connected) :
    IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} longForkEndpoint ↔
      Nonempty (longFork ≃g G) ∨ Nonempty (pairedLongFork ≃g G) := by
  refine ⟨connected_lap_second_endpoint_iso G con,?_⟩
  intro h
  rcases h with h|h
  · rw [←StarMatrixPolynomials.lap_charpoly_iso (Classical.choice h)]
    exact longForkEndpoint_greatest
  · rw [←StarMatrixPolynomials.lap_charpoly_iso (Classical.choice h)]
    exact paired_long_fork_attains_second_gap

#print axioms connected_lap_second_endpoint_iff
end LapComplement
