import BipartiteMatchingCover
import MatchingSlaterSingleton

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem matching_le_any_vertex_cover {M : Family V} (m : IsMaximum G M) {C : Finset V}
    (cov : G.IsVertexCover (C:Set V)) : M.card≤C.card := by
  classical
  have pick (p : M) : ∃ v∈C,v∈p.val := by
    obtain ⟨x,y,h,r⟩ := (edge_iff' G _).mp (m.1 p.2)
    rcases cov h with l|r'
    · exact ⟨x,l,r.symm ▸ mem_insert_self _ _⟩
    · exact ⟨y,r',r.symm ▸ (mem_insert_of_mem (mem_singleton_self _))⟩
  choose f hC hm using pick
  let e (p : M) : C := ⟨f p,hC p⟩
  have inj : Function.Injective e := by
    intro p q eq
    by_contra ne
    have pq : p.val≠q.val := fun h=>ne (Subtype.ext h)
    have dis := m.2.1 _ p.2 _ q.2 pq
    have fe : f p=f q := congrArg Subtype.val eq
    exact Finset.disjoint_left.mp dis (hm p) (fe.symm ▸ hm q)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e inj

theorem konig_vertex_cover {M : Family V} (m : IsMaximum G M) (bip : G.IsBipartite) :
    ∃ C : Finset V,G.IsVertexCover (C:Set V) ∧ C.card=M.card := by
  obtain ⟨C,cov,upper⟩ := bipartite_cover_of_maximum G m bip
  exact ⟨C,cov,upper.antisymm (matching_le_any_vertex_cover G m cov)⟩

theorem row5081 {M : Family V} (m : IsMaximum G M) {C : Finset V}
    (minimum : ∀ D : Finset V,G.IsVertexCover (D:Set V) → C.card≤D.card)
    (bad : M.card<C.card) : ¬G.IsBipartite := by
  intro b
  obtain ⟨D,cov,e⟩ := konig_vertex_cover G m b
  exact (not_lt_of_ge ((minimum D cov).trans_eq e)) bad

theorem row5082 {M : Family V} (m : IsMaximum G M) {C : Finset V}
    (minimum : ∀ D : Finset V,G.IsVertexCover (D:Set V) → C.card≤D.card)
    (bad : M.card<C.card) : ¬G.IsTree :=
  fun t => row5081 G m minimum bad t.isBipartite

theorem row5052 [Nontrivial V] {M : Family V} (m : IsMaximum G M) {C : Finset V}
    (minimum : ∀ D : Finset V,G.IsVertexCover (D:Set V) → C.card≤D.card)
    (bad : 5*M.card<4*C.card+1) : ¬G.IsTree := by
  intro t
  obtain ⟨x⟩ := t.connected.nonempty
  obtain ⟨y,e⟩ := t.connected.preconnected.exists_adj_of_nontrivial x
  have mp := one_le_of_edge G m e
  obtain ⟨D,cov,dc⟩ := konig_vertex_cover G m t.isBipartite
  have cp := minimum D cov
  omega

theorem singleton_row5052_counterexample :
    let G : SimpleGraph Unit := ⊥
    IsMaximum G (∅ : Family Unit) ∧ G.IsTree ∧
      G.IsVertexCover (∅ : Set Unit) ∧
      (∀ D : Finset Unit,G.IsVertexCover (D:Set Unit) → (∅ : Finset Unit).card≤D.card) ∧
      5*(∅ : Family Unit).card<4*(∅ : Finset Unit).card+1 := by
  exact ⟨singleton_sharp.1,singleton_sharp.2.2,isVertexCover_bot _,by simp,by simp⟩

#print axioms konig_vertex_cover
#print axioms row5052
#print axioms row5081
#print axioms row5082
#print axioms singleton_row5052_counterexample
end MaximumMatchingAugment
