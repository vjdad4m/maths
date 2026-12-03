import LapForkEndpointEmbedding
import LapForkEndpointTwins
import LapPairedForkMaximum
import StarLapIso

open Matrix Polynomial SimpleGraph
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem connected_lap_endpoint_iso (con : G.Connected)
    (max : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} forkEndpoint) :
    Nonempty (forkGraph ≃g G) ∨ Nonempty (pairedFork ≃g G) := by
  obtain ⟨e,sur,he,eq⟩ := connected_lap_endpoint_fork G con max
  let f : Fin 5 ≃ V := Equiv.ofBijective e ⟨e.injective,sur⟩
  have other (i j : Fin 5) (adj : G.Adj (e i) (e j)) (no : ¬forkGraph.Adj i j) :
      shortPair i j :=
    fork_equal_distinct_coordinates (fun h=>adj.ne (congrArg e h)) (eq i j adj no)
  by_cases paired : G.Adj (e 1) (e 2)
  · refine Or.inr ⟨⟨f,?_⟩⟩
    intro i j
    change G.Adj (e i) (e j) ↔ forkGraph.Adj i j ∨ shortPair i j
    constructor
    · intro adj
      by_cases existsAlready : forkGraph.Adj i j
      · exact Or.inl existsAlready
      · exact Or.inr (other i j adj existsAlready)
    · rintro (adj|pair)
      · exact he i j adj
      · rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact paired
        · exact paired.symm
  · refine Or.inl ⟨⟨f,?_⟩⟩
    intro i j
    change G.Adj (e i) (e j) ↔ forkGraph.Adj i j
    refine ⟨fun adj=>?_,he i j⟩
    by_contra no
    rcases other i j adj no with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact paired adj
    · exact paired adj.symm

/-- Among finite connected graphs the fork and the fork with its two
short leaves joined are the only sharp examples, up to relabeling. -/
theorem connected_lap_endpoint_iff (con : G.Connected) :
    IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} forkEndpoint ↔
      Nonempty (forkGraph ≃g G) ∨ Nonempty (pairedFork ≃g G) := by
  refine ⟨connected_lap_endpoint_iso G con,?_⟩
  intro h
  rcases h with h|h
  · rw [←StarMatrixPolynomials.lap_charpoly_iso (Classical.choice h)]
    exact forkEndpoint_greatest
  · rw [←StarMatrixPolynomials.lap_charpoly_iso (Classical.choice h)]
    exact paired_fork_attains_sharp_gap

#print axioms connected_lap_endpoint_iff
end LapComplement
