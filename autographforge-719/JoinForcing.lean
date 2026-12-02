import ExactClawZ

/-! A zero-forcing set in a graph with disconnected complement can be
connected by adding one vertex, or by swapping the first force's blue neighbor. -/
namespace PlanarComplementForcing
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem blue_later {S : Finset V} {n m : ℕ} (le : n≤m) {v : V}
    (h : Blue G S n v) : Blue G S m v := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem forces_to_blue {S : Finset V} (force : TriangleForcing.Forces G 1 S) :
    ∀ v,∃ t,Blue G S t v := by
  classical
  let X := (univ : Finset V).filter (fun v=>∃ n,Blue G S n v)
  have spec (v : V) : v∈X ↔ ∃ n,Blue G S n v := by simp [X]
  have finite_time (L : Finset V) (w : ∀v∈L,∃ n,Blue G S n v) :
      ∃ N,∀v∈L,Blue G S N v := by
    induction L using Finset.induction_on with
    | empty => exact ⟨0,fun _ h=>(notMem_empty _ h).elim⟩
    | @insert a L ih0 ih =>
      obtain ⟨u,hu⟩ := w a (mem_insert_self _ _)
      obtain ⟨v,hv⟩ := ih (fun s hs=>w s (mem_insert_of_mem hs))
      refine ⟨max u v,fun c hc=>?_⟩
      rcases mem_insert.mp hc with rfl|hs
      · exact blue_later G (le_max_left _ _) hu
      · exact blue_later G (le_max_right _ _) (hv c hs)
  obtain ⟨N,ht⟩ := finite_time X (fun v hv=>(spec v).mp hv)
  have good (v : V) : v∈X ↔ Blue G S N v := ⟨ht v,fun h=>(spec v).mpr ⟨N,h⟩⟩
  have stable : TriangleForcing.Stable G 1 X := by
    intro u hu hcount z hz
    by_contra n
    have zmem : z∈(G.neighborFinset u)\X := mem_sdiff.mpr ⟨hz,n⟩
    have unique (w : V) (adj : G.Adj u w) (notBlue : ¬Blue G S N w) : w=z :=
      card_le_one.mp hcount w (mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr adj,
        fun h=>notBlue ((good w).mp h)⟩) z zmem
    have p : Blue G S (N+1) z := Or.inr ⟨u,ht u hu,(G.mem_neighborFinset _ _).mp hz,unique⟩
    exact n ((spec z).mpr ⟨N+1,p⟩)
  have eq := force X (fun v hv=>(spec v).mpr ⟨0,hv⟩) stable
  exact fun v=>⟨N,ht v (eq.symm ▸ mem_univ v)⟩

private theorem seed_has_member [Nonempty V] {S : Finset V}
    (force : TriangleForcing.Forces G 1 S) : S.Nonempty := by
  by_contra none
  have st : TriangleForcing.Stable G 1 S := fun u hu=> (none ⟨u,hu⟩).elim
  have un := force S subset_rfl st
  obtain ⟨v⟩ := ‹Nonempty V›
  exact none ⟨v,un.symm ▸ mem_univ _⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem connected_if_mixed {S : Finset V} {a b : V} (aS : a∈S) (bS : b∈S)
    (ab : ¬Gᶜ.Reachable a b) : (G.induce (S : Set V)).Connected := by
  apply two_centers G aS bS (cross_adj G ab)
  intro x _
  by_cases q : Gᶜ.Reachable a x
  · exact Or.inr (Or.inr (cross_adj G (fun h=>ab (q.trans h.symm))))
  · exact Or.inr (Or.inl (cross_adj G q))

theorem join_add_one [Nonempty V] {S : Finset V} (force : TriangleForcing.Forces G 1 S)
    (d : ∃ a b,¬Gᶜ.Reachable a b) :
    ∃ T : Finset V,ConnectedForces G T ∧ T.card≤S.card+1 := by
  classical
  obtain ⟨a,aS⟩ := seed_has_member G force
  by_cases mixed : ∃ b∈S,¬Gᶜ.Reachable a b
  · obtain ⟨b,bS,ab⟩ := mixed
    exact ⟨S,⟨connected_if_mixed G aS bS ab,forces_to_blue G force⟩,by omega⟩
  · push Not at mixed
    obtain ⟨b,ab⟩ := outside_at G d a
    have bn : b∉S := fun t=>ab (mixed b t)
    let T := insert b S
    have con : (G.induce (T : Set V)).Connected := by
      apply center_connected G (mem_insert_self _ _)
      intro u hu ub
      have uS := (mem_insert.mp hu).resolve_left ub
      exact cross_adj G (fun h=>ab ((mixed u uS).trans h.symm))
    have fT : TriangleForcing.Forces G 1 T := fun X h st=>force X (subset_insert _ _ |>.trans h) st
    have ct : T.card=S.card+1 := card_insert_of_notMem bn
    exact ⟨T,⟨con,forces_to_blue G fT⟩,ct.le⟩

theorem join_swap [Nonempty V] {S : Finset V} (force : TriangleForcing.Forces G 1 S)
    (d : ∃ a b,¬Gᶜ.Reachable a b)
    (parent_has_blue_neighbor : ∀ u∈S,(G.neighborFinset u\S).card=1→∃ w∈S,G.Adj u w) :
    ∃ T : Finset V,ConnectedForces G T ∧ T.card=S.card := by
  classical
  obtain ⟨a,aS⟩ := seed_has_member G force
  by_cases mixed : ∃ b∈S,¬Gᶜ.Reachable a b
  · obtain ⟨b,bS,ab⟩ := mixed
    exact ⟨S,⟨connected_if_mixed G aS bS ab,forces_to_blue G force⟩,rfl⟩
  · push Not at mixed
    obtain ⟨b,ab⟩ := outside_at G d a
    have bn : b∉S := fun t=>ab (mixed b t)
    have first : ∃ u∈S,(G.neighborFinset u\S).card≤1 := by
      by_contra! h
      have stable : TriangleForcing.Stable G 1 S := fun u hu le=>False.elim ((not_le_of_gt (h u hu)) le)
      exact bn ((force S subset_rfl stable).symm ▸ mem_univ b)
    obtain ⟨u,uS,le⟩ := first
    have ub : G.Adj u b := cross_adj G (fun h=>ab ((mixed u uS).trans h))
    have bWhite : b∈G.neighborFinset u\S := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ub,bn⟩
    have c1 : (G.neighborFinset u\S).card=1 :=
      le_antisymm le (card_pos.mpr ⟨b,bWhite⟩)
    obtain ⟨w,wS,uw⟩ := parent_has_blue_neighbor u uS c1
    let T := insert b (S.erase w)
    have con : (G.induce (T : Set V)).Connected := by
      apply center_connected G (mem_insert_self _ _)
      intro v hv vb
      have vS : v∈S := (mem_erase.mp ((mem_insert.mp hv).resolve_left vb)).2
      exact cross_adj G (fun h=>ab ((mixed v vS).trans h.symm))
    have fT : TriangleForcing.Forces G 1 T := by
      intro X TX st
      have uX : u∈X := TX (mem_insert_of_mem (mem_erase.mpr ⟨uw.ne,uS⟩))
      have bX : b∈X := TX (mem_insert_self _ _)
      have hidden : (G.neighborFinset u\X)⊆{w} := by
        intro v hv
        obtain ⟨vN,vX⟩ := mem_sdiff.mp hv
        apply mem_singleton.mpr
        by_contra vw
        by_cases vs : v∈S
        · exact vX (TX (mem_insert_of_mem (mem_erase.mpr ⟨vw,vs⟩)))
        · have e := card_le_one.mp le v (mem_sdiff.mpr ⟨vN,vs⟩) b bWhite
          exact vX (e.symm ▸ bX)
      have le1 := card_le_card hidden
      rw [card_singleton] at le1
      have wX : w∈X := st u uX le1 ((G.mem_neighborFinset _ _).mpr uw)
      apply force X _ st
      intro v vS
      by_cases vw : v=w
      · exact vw.symm ▸ wX
      · exact TX (mem_insert_of_mem (mem_erase.mpr ⟨vw,vS⟩))
    have card : T.card=S.card := by
      change (insert b (S.erase w)).card=_
      rw [card_insert_of_notMem (fun h=>bn (mem_erase.mp h).2),card_erase_of_mem wS]
      have p := card_pos.mpr ⟨w,wS⟩
      omega
    exact ⟨T,⟨con,forces_to_blue G fT⟩,card⟩

theorem min_degree_supplies_parent (deg : ∀ v,2≤G.degree v)
    {S : Finset V} (u : V) (_ : u∈S) (eq : (G.neighborFinset u\S).card=1) :
    ∃ w∈S,G.Adj u w := by
  have c := card_sdiff_add_card_inter (G.neighborFinset u) S
  rw [card_neighborFinset_eq_degree,eq] at c
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<((G.neighborFinset u)∩S).card by have := deg u; omega)
  exact ⟨w,(mem_inter.mp hw).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1⟩

#print axioms forces_to_blue
#print axioms join_add_one
#print axioms join_swap
end PlanarComplementForcing
