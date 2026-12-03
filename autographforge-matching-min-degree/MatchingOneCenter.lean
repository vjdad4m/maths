import MaximumMatchingAugment

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem one_le_of_edge {M : Family V} (m : IsMaximum G M) {x y : V}
    (e : G.Adj x y) : 1≤M.card := by
  have E : ({x,y}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨x,y,e,rfl⟩
  have h := m.2.2 {({x,y}:Finset V)} (singleton_subset_iff.mpr E) (by simp [Matching])
  simpa only [card_singleton] using h

theorem two_le_of_disjoint_edges {M : Family V} (m : IsMaximum G M)
    {p q : Finset V} (ep : p∈edges G) (eq : q∈edges G) (d : Disjoint p q) :
    2≤M.card := by
  obtain ⟨a,b,ab,e⟩ := (edge_iff' G _).mp ep
  have ap : a∈p := e ▸ mem_insert_self _ _
  have pq : p≠q := fun h => Finset.disjoint_left.mp d ap (h ▸ ap)
  have f : ∀ s∈({q}:Family V), Disjoint p s := fun s hs => (mem_singleton.mp hs).symm ▸ d
  have mt : Matching ({q}:Family V) := by simp [Matching]
  have h := m.2.2 {p,q} (insert_subset ep (singleton_subset_iff.mpr eq)) (add_matching mt f)
  rwa [card_pair pq] at h

theorem incident_of_small_matching {M : Family V} (m : IsMaximum G M)
    (small : M.card≤1) {c : V} (large : 3≤G.degree c)
    {a b : V} (ab : G.Adj a b) : a=c ∨ b=c := by
  classical
  by_contra! h
  have notsub : ¬ G.neighborFinset c ⊆ {a,b} := by
    intro inc
    have low := card_le_card inc
    rw [G.card_neighborFinset_eq_degree,card_pair ab.ne] at low
    omega
  obtain ⟨w,hw,notmem⟩ := Finset.not_subset.mp notsub
  have e := (G.mem_neighborFinset _ _).mp hw
  have e₁ : ({a,b}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨a,b,ab,rfl⟩
  have e₂ : ({c,w}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨c,w,e,rfl⟩
  have d : Disjoint ({c,w}:Finset V) {a,b} := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rcases (show i=c ∨ i=w by simpa using hi) with rfl|rfl
    · simp [Ne.symm h.1,Ne.symm h.2] at hj
    · exact notmem hj
  have := two_le_of_disjoint_edges G m e₂ e₁ d
  omega

#print axioms incident_of_small_matching
end MaximumMatchingAugment
