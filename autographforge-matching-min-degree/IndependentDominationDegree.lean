import MatchingTotal

namespace IndependentDominationDegree
open SimpleGraph MatchingTotal Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Complete a given vertex to a maximal independent set. Its whole open
neighborhood is excluded, even when the completion is not maximum globally. -/
theorem degree_bound (a : V) :
    independentDominationNumber G+G.degree a≤Fintype.card V := by
  classical
  let C := (univ : Finset V).powerset.filter (fun (S : Finset V)=>a∈S ∧ G.IsIndepSet (S:Set V))
  have one : ({a}:Finset V)∈C := by simp [C]
  obtain ⟨S,hS,best⟩ := exists_max_image C Finset.card ⟨{a},one⟩
  have ⟨ha,hi⟩ := (mem_filter.mp hS).2
  have dom : Dominates G S := by
    intro x
    by_contra! h
    have ind : G.IsIndepSet (↑(insert x S):Set V) := by
      intro u hu v hv ne uv
      change u∈insert x S at hu
      change v∈insert x S at hv
      rcases mem_insert.mp hu with rfl|uS <;> rcases mem_insert.mp hv with rfl|vS
      · exact ne rfl
      · exact h.2 v vS uv
      · exact h.2 u uS uv.symm
      · exact hi uS vS ne uv
    have top := best (insert x S) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),mem_insert_of_mem ha,ind⟩)
    rw [card_insert_of_notMem h.1] at top
    omega
  have dj : Disjoint S (G.neighborFinset a) := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    have e := (G.mem_neighborFinset a v).mp h
    exact hi ha hv e.ne e
  have nc := card_le_univ (S∪G.neighborFinset a)
  rw [card_union_of_disjoint dj,card_neighborFinset_eq_degree] at nc
  have m : independentDominationNumber G≤S.card :=
    Nat.sInf_le (s:={n | ∃ D : Finset V, Dominates G D ∧ G.IsIndepSet (D:Set V) ∧ D.card=n})
      ⟨S,dom,hi,rfl⟩
  omega

theorem row5323 (cap : Fintype.card V≤ independentDominationNumber G+3) :
    ∀ a,G.degree a≤3 := by
  intro a
  have b := degree_bound G a
  omega

#print axioms row5323
end IndependentDominationDegree
