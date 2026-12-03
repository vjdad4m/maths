import LapDisjointEdges

open Matrix SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]

def edgeContrast (a b : V) (i : V) : ℝ :=
  if i=a then 1 else if i=b then -1 else 0

theorem single_edge_neighbors_left {a b : V} (ne : a≠b) :
    (SimpleGraph.edge a b).neighborFinset a={b} := by
  ext j
  simp [mem_neighborFinset,edge_adj,ne,ne.symm,eq_comm (a:=a)]
  exact fun q=>q ▸ ne.symm

theorem single_edge_neighbors_right {a b : V} (ne : a≠b) :
    (SimpleGraph.edge a b).neighborFinset b={a} := by
  ext j
  rw [mem_neighborFinset,edge_adj,mem_singleton]
  constructor
  · intro h
    rcases h.1 with h|h
    · exact False.elim (ne h.1.symm)
    · exact h.2
  · rintro rfl
    exact ⟨Or.inr ⟨rfl,rfl⟩,ne.symm⟩

theorem single_edge_neighbors_other (a b i : V) (ha : i≠a) (hb : i≠b) :
    (SimpleGraph.edge a b).neighborFinset i=∅ := by
  ext j
  simp [mem_neighborFinset,edge_adj,ha,hb]

theorem single_edge_degree {a b : V} (ne : a≠b) (i : V) :
    (SimpleGraph.edge a b).degree i=if i=a ∨ i=b then 1 else 0 := by
  rw [←card_neighborFinset_eq_degree]
  by_cases a' : i=a
  · subst i
    simp [single_edge_neighbors_left ne]
  · by_cases b' : i=b
    · subst i
      simp [single_edge_neighbors_right ne]
    · simp [single_edge_neighbors_other a b i a' b',a',b']

theorem lap_single_edge_rank_one {a b : V} (ne : a≠b) :
    (SimpleGraph.edge a b).lapMatrix ℝ=vecMulVec (edgeContrast a b) (edgeContrast a b) := by
  ext i j
  simp only [SimpleGraph.lapMatrix,degMatrix,Matrix.sub_apply,Matrix.diagonal_apply,
    adjMatrix_apply,edge_adj,single_edge_degree ne,vecMulVec_apply,edgeContrast]
  by_cases iA : i=a
  · subst i
    by_cases jA : j=a
    · subst j
      simp [ne,ne.symm]
    · by_cases jB : j=b
      · subst j
        simp [ne,ne.symm]
      · simp [ne,ne.symm,jA,Ne.symm jA,jB]
  · by_cases iB : i=b
    · subst i
      by_cases jA : j=a
      · subst j
        simp [ne,ne.symm]
      · by_cases jB : j=b
        · subst j
          simp [ne,ne.symm]
        · simp [ne,ne.symm,jA,jB,Ne.symm jB]
    · simp [iA,iB]

#print axioms lap_single_edge_rank_one
end LapComplement
