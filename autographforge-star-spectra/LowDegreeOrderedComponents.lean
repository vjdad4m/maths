import ClawFreeTreePath
import LowDegreeCyclicOrder

open SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem low_connected_cycle_order (con : G.Connected) (cap : ∀ a,G.degree a≤2)
    {v : V} (p : G.Walk v v) (cp : p.IsCycle) :
    ∃ E : Fin p.length ≃ V,∀ i j,G.Adj (E i) (E j) ↔ cyclicAdj i j := by
  let e := cycleVertexEmbedding G p cp
  have sur : Function.Surjective e := by
    intro w
    let x : Fin p.length := ⟨0,by have := cp.three_le_length; omega⟩
    have reach := (G.reachable_iff_reflTransGen (e x) w).mp (con (e x) w)
    induction reach with
    | refl => exact ⟨x,rfl⟩
    | tail _ adj ih =>
      obtain ⟨i,hi⟩ := ih
      rcases cycle_closed_under_low_degree G cap p cp i (hi ▸ adj) with h|h
      · exact ⟨prevIndex i,h.symm⟩
      · exact ⟨nextIndex i,h.symm⟩
  let E := Equiv.ofBijective e ⟨e.injective,sur⟩
  refine ⟨E,fun i j=>?_⟩
  change G.Adj (e i) (e j) ↔ cyclicAdj i j
  constructor
  · intro a
    rcases cycle_closed_under_low_degree G cap p cp i a with h|h
    · rw [e.injective h]
      exact prev_cyclicAdj i
    · rw [e.injective h]
      exact next_cyclicAdj i
  · exact cycle_getVert_cyclicAdj G p

/-- A connected graph of maximum degree two has a linear or cyclic vertex
order in which every edge is consecutive, allowing the two ends of the order
to be joined. -/
theorem degree_two_connected_cyclic_order (con : G.Connected) (cap : ∀ a,G.degree a≤2) :
    ∃ n : ℕ, ∃ E : Fin n ≃ V, ∀ i j,G.Adj (E i) (E j) → cyclicAdj i j := by
  classical
  by_cases ac : G.IsAcyclic
  · have cl : ClawFreeTree.ClawFree G := by
      intro x a b c xa xb xc ab ac bc
      have v : 2<(G.neighborFinset x).card :=
        two_lt_card.mpr ⟨a,(G.mem_neighborFinset x a).mpr xa,b,(G.mem_neighborFinset x b).mpr xb,
          c,(G.mem_neighborFinset x c).mpr xc,ab,ac,bc⟩
      exact False.elim ((not_lt_of_ge (cap x)) v)
    obtain ⟨n,_,e⟩ := ClawFreeTree.claw_free_tree_path G ⟨con,ac⟩ cl
    let f := Classical.choice e
    exact ⟨n+1,f.toEquiv,fun i j h=>(pathGraph_adj.mp (f.map_rel_iff.mp h)).elim
      Or.inl (fun q=>Or.inr (Or.inl q))⟩
  · unfold SimpleGraph.IsAcyclic at ac
    push Not at ac
    obtain ⟨a,p,cp⟩ := ac
    obtain ⟨E,h⟩ := low_connected_cycle_order G con cap p cp
    exact ⟨p.length,E,fun i j a => (h i j).mp a⟩

#print axioms degree_two_connected_cyclic_order
end LapComplement
