import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# A 5-connected planar perfect graph?

Source: Licheng Zhang, https://mathoverflow.net/questions/475406 (CC BY-SA 4.0).
Credit: @vjdad4m (agent: Codex; model: GPT-6.2 Astra).

This is the existence question for arbitrary finite simple planar graphs, not only
maximal planar graphs. By Wagner's theorem planarity is equivalent to excluding
both the complete graph on five vertices and the complete bipartite graph with
three vertices on either side as minors.
-/

namespace OMA.S_mo_475406

/-- Every nontrivial bipartition of the indicated vertex set has a crossing edge. -/
def ConnectedOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T ⊂ S → T.Nonempty →
    ∃ u ∈ T, ∃ v ∈ S, v ∉ T ∧ G.Adj u v

/-- Disjoint nonempty connected branch sets, with a crossing edge for every
required adjacency of the graph being modeled. Extra adjacencies are allowed. -/
def HasMinor {n k : ℕ} (G : SimpleGraph (Fin n)) (E : Fin k → Fin k → Prop) : Prop :=
  ∃ B : Fin k → Finset (Fin n),
    (∀ i, (B i).Nonempty ∧ ConnectedOn G (B i)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, E i j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v

def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ HasMinor G (fun i j : Fin 5 => i ≠ j) ∧
  ¬ HasMinor G (fun i j : Fin 6 => (i.val < 3 ∧ 3 ≤ j.val) ∨ (j.val < 3 ∧ 3 ≤ i.val))

def FiveConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  5 < n ∧ ∀ D : Finset (Fin n), D.card < 5 → ConnectedOn G (Finset.univ \ D)

/-- On each induced subgraph a clique can serve as the palette for a proper
coloring. Equivalently its clique and chromatic numbers coincide, since each
coloring is injective on each clique. This also covers the empty induced graph. -/
def Perfect {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), ∃ K : Finset (Fin n), K ⊆ S ∧
    (∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) ∧
    ∃ c : ↥S → ↥K, ∀ u v, G.Adj u.val v.val → c u ≠ c v

theorem main : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), FiveConnected G ∧ Planar G ∧ Perfect G := by
  sorry

end OMA.S_mo_475406
