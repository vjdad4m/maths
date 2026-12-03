import MaximumMatchingAugment

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem used_card_le {M : Family V} (m : IsMaximum G M) : (used M).card ≤ 2*M.card := by
  calc (used M).card ≤ ∑ e∈M, e.card := card_biUnion_le
    _ = ∑ _e∈M, 2 := sum_congr rfl fun e he => by
      obtain ⟨a,b,h,rfl⟩ := (edge_iff' G _).mp (m.1 he)
      simp [h.ne]
    _ = 2*M.card := by simp [Nat.mul_comm]

theorem unmatched_neighbors_used {M : Family V} (m : IsMaximum G M) {x : V}
    (hx : x∉used M) : G.neighborFinset x ⊆ used M := by
  intro y hy
  by_contra miss
  exact adj_unmatched_impossible G m hx miss ((G.mem_neighborFinset _ _).mp hy)

def picked (p : Finset V) (x : V) := p.filter (G.Adj x)

private theorem degree_neighborhood_sum {M : Family V} (m : IsMaximum G M) {x : V}
    (hx : x∉used M) : G.degree x ≤ ∑ p∈M, (picked G p x).card := by
  classical
  rw [←G.card_neighborFinset_eq_degree]
  have sub : G.neighborFinset x ⊆ M.biUnion (fun p=>picked G p x) := by
    intro w hw
    obtain ⟨p,hp,w⟩ := mem_used.mp (unmatched_neighbors_used G m hx hw)
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨w,(G.mem_neighborFinset _ _).mp hw⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

omit [Fintype V] in
private theorem picked_pair (x a b : V) (ab : a≠b) :
    (picked G {a,b} x).card =
      (if G.Adj x a then 1 else 0)+(if G.Adj x b then 1 else 0) := by
  by_cases ha : G.Adj x a <;> by_cases hb : G.Adj x b <;> simp [picked,filter_insert,filter_singleton,ha,hb,ab]

private theorem pair_score_le {M : Family V} (m : IsMaximum G M) {x y : V}
    (hx : x∉used M) (hy : y∉used M) (xy : x≠y) {p : Finset V} (hp : p∈M) :
    (picked G p x).card+(picked G p y).card≤2 := by
  obtain ⟨a,b,e,rfl⟩ := (edge_iff' G _).mp (m.1 hp)
  have no₁ : ¬ (G.Adj x a ∧ G.Adj y b) := fun h =>
    two_edge_augment_impossible G m hx hy xy hp e.ne h.1 h.2
  have hp' : ({b,a}:Finset V)∈M := by rwa [pair_comm]
  have no₂ : ¬ (G.Adj x b ∧ G.Adj y a) := fun h =>
    two_edge_augment_impossible G m hx hy xy hp' e.ne.symm h.1 h.2
  rw [picked_pair G x a b e.ne,picked_pair G y a b e.ne]
  by_cases xa : G.Adj x a <;> by_cases xb : G.Adj x b <;>
    by_cases ya : G.Adj y a <;> by_cases yb : G.Adj y b <;>
    simp_all

theorem two_unmatched_degree_sum {M : Family V} (m : IsMaximum G M) {x y : V}
    (hx : x∉used M) (hy : y∉used M) (xy : x≠y) :
    G.degree x+G.degree y≤2*M.card := by
  calc
    _ ≤ (∑ p∈M, (picked G p x).card)+(∑ p∈M, (picked G p y).card) :=
      Nat.add_le_add (degree_neighborhood_sum G m hx) (degree_neighborhood_sum G m hy)
    _ = ∑ p∈M, ((picked G p x).card+(picked G p y).card) := by rw [sum_add_distrib]
    _ ≤ ∑ _p∈M, 2 := sum_le_sum fun p hp => pair_score_le G m hx hy xy hp
    _ = _ := by simp [Nat.mul_comm]

theorem minimum_degree_bound {M : Family V} (m : IsMaximum G M) :
    min G.minDegree (Fintype.card V/2) ≤ M.card := by
  by_cases h : Fintype.card V/2 ≤ M.card
  · exact (min_le_right _ _).trans h
  have hn := used_card_le G m
  let R := univ \ used M
  have hc : R.card + (used M).card = Fintype.card V := by
    simpa [R] using card_sdiff_add_card_eq_card (subset_univ (used M))
  have hr : 1 < R.card := by omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp hr
  have hxy := two_unmatched_degree_sum G m (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 xy
  have xlo := G.minDegree_le_degree x
  have ylo := G.minDegree_le_degree y
  exact (min_le_left _ _).trans (show G.minDegree≤M.card by omega)

#print axioms minimum_degree_bound
end MaximumMatchingAugment
