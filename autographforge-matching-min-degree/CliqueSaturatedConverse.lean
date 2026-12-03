import CliqueSaturatedStructure
import ClawFreeCoverSharp

namespace MaximumMatchingAugment.CliqueSaturated
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem crossing_star {C : Finset V}
    (t : ∀ ⦃a b x y⦄, a∈C → b∈C → a≠b → x∉C → y∉C → x≠y →
      G.Adj x a → G.Adj y b → False) :
    (∃ a∈C,∀ ⦃x b⦄,x∉C → b∈C → G.Adj x b → b=a) ∨
    (∃ x∉C,∀ ⦃y b⦄,y∉C → b∈C → G.Adj y b → y=x) ∨
    (∀ ⦃x b⦄,x∉C → b∈C → ¬G.Adj x b) := by
  classical
  by_cases hc : ∃ x∉C,∃ a∈C,G.Adj x a
  · obtain ⟨x,hx,a,ha,xa⟩ := hc
    by_cases hd : ∃ y∉C, y≠x ∧ ∃ b∈C,G.Adj y b
    · obtain ⟨y,hy,yx,b,hb,yb⟩ := hd
      have ba : b=a := by
        by_contra hb'
        exact t hb ha hb' hy hx yx yb xa
      subst b
      refine Or.inl ⟨a,ha,?_⟩
      intro z b hz hb zb
      by_contra hba
      by_cases zx : z=x
      · subst z
        exact t hb ha hba hx hy yx.symm zb yb
      · exact t hb ha hba hz hx zx zb xa
    · refine Or.inr (Or.inl ⟨x,hx,?_⟩)
      intro y b hy hb yb
      by_contra q
      exact hd ⟨y,hy,q,b,hb,yb⟩
  · refine Or.inr (Or.inr ?_)
    intro x b hx hb e
    exact hc ⟨x,hx,b,hb,e⟩

theorem at_most_one_outside_used {M : Family V} {C : Finset V} (m : IsMaximum G M)
    (ind : ∀ ⦃x y⦄, x∉C → y∉C → ¬G.Adj x y)
    (t : ∀ ⦃a b x y⦄, a∈C → b∈C → a≠b → x∉C → y∉C → x≠y →
      G.Adj x a → G.Adj y b → False) : (used M \ C).card ≤ 1 := by
  classical
  have pick (x : V) (xu : x∈used M \ C) : ∃ a∈C,G.Adj x a ∧ ({x,a}:Finset V)∈M := by
    obtain ⟨hxu,hx⟩ := mem_sdiff.mp xu
    obtain ⟨p,hp,xp⟩ := mem_used.mp hxu
    obtain ⟨a,b,ab,rfl⟩ := (edge_iff' G _).mp (m.1 hp)
    rcases (show x=a ∨ x=b by simpa using xp) with rfl|rfl
    · exact ⟨b,Classical.byContradiction fun q=>ind hx q ab,ab,hp⟩
    · refine ⟨a,Classical.byContradiction fun q=>ind hx q ab.symm,ab.symm,?_⟩
      simpa only [pair_comm] using hp
  by_contra! h
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp h
  obtain ⟨a,ha,xa,am⟩ := pick x hx
  obtain ⟨b,hb,yb,bm⟩ := pick y hy
  have xC := (mem_sdiff.mp hx).2
  have yC := (mem_sdiff.mp hy).2
  have neq : ({x,a}:Finset V) ≠ {y,b} := by
    intro e
    have q : x∈({y,b}:Finset V) := e ▸ mem_insert_self _ _
    rcases (show x=y ∨ x=b by simpa using q) with rfl|rfl
    · exact xy rfl
    · exact xC hb
  have ab : a≠b := by
    intro e
    subst b
    exact Finset.disjoint_left.mp (m.2.1 _ am _ bm neq)
      (by simp : a∈({x,a}:Finset V)) (by simp : a∈({y,a}:Finset V))
  exact t ha hb ab xC yC xy xa yb

theorem matching_bound_of_partition {M : Family V} {C : Finset V} (m : IsMaximum G M)
    (ind : ∀ ⦃x y⦄, x∉C → y∉C → ¬G.Adj x y)
    (t : ∀ ⦃a b x y⦄, a∈C → b∈C → a≠b → x∉C → y∉C → x≠y →
      G.Adj x a → G.Adj y b → False)
    (even_or_isolated : Even C.card ∨ (∀ ⦃x b⦄,x∉C → b∈C → ¬G.Adj x b)) :
    2*M.card≤C.card := by
  classical
  rcases even_or_isolated with ⟨k,hk⟩|iso
  · have one := at_most_one_outside_used G m ind t
    have sub : used M ⊆ C ∪ (used M \ C) := by
      intro x hx
      by_cases q : x∈C
      · exact mem_union_left _ q
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,q⟩)
    have cap := (card_le_card sub).trans (card_union_le C (used M \ C))
    rw [used_card_eq G m] at cap
    omega
  · have sub : used M⊆C := by
      intro x hx
      by_contra hx'
      obtain ⟨p,hp,xp⟩ := mem_used.mp hx
      obtain ⟨a,b,ab,rfl⟩ := (edge_iff' G _).mp (m.1 hp)
      rcases (show x=a ∨ x=b by simpa using xp) with rfl|rfl
      · by_cases hb : b∈C
        · exact iso hx' hb ab
        · exact ind hx' hb ab
      · by_cases ha : a∈C
        · exact iso hx' ha ab.symm
        · exact ind hx' ha ab.symm
    rw [←used_card_eq G m]
    exact card_le_card sub

/-- Exact characterization by a maximum clique and its remaining edges. -/
theorem characterize {M : Family V} (m : IsMaximum G M) :
    2*M.card≤G.cliqueNum ↔
    ∃ C : Finset V, G.IsClique (C:Set V) ∧ C.card=G.cliqueNum ∧
      (∀ ⦃x y⦄, x∉C → y∉C → ¬G.Adj x y) ∧
      (∀ ⦃a b x y⦄, a∈C → b∈C → a≠b → x∉C → y∉C → x≠y →
        G.Adj x a → G.Adj y b → False) ∧
      (Even C.card ∨ (∀ ⦃x b⦄,x∉C → b∈C → ¬G.Adj x b)) := by
  refine ⟨extreme_clique_partition_full G m,?_⟩
  rintro ⟨C,_,q,i,t,u⟩
  exact q ▸ matching_bound_of_partition G m i t u

#print axioms characterize
#print axioms crossing_star
#print axioms matching_bound_of_partition
end MaximumMatchingAugment.CliqueSaturated
