import MatchingClawFree

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem two_unmatched_same_end {M : Family V} (m : IsMaximum G M)
    (claw : ClawFreeTree.ClawFree G) {a b x y : V}
    (h : ({a,b}:Finset V)∈M) (ab : G.Adj a b)
    (hx : x∉used M) (hy : y∉used M) (xy : x≠y)
    (xa : G.Adj x a) (ya : G.Adj y a) : False := by
  have xb : ¬G.Adj x b := fun e => two_edge_augment_impossible G m hy hx xy.symm h ab.ne ya e
  have yb : ¬G.Adj y b := fun e => two_edge_augment_impossible G m hx hy xy h ab.ne xa e
  have bx : b≠x := fun e =>
    not_mem_used_of_mem hx h (e ▸ (mem_insert_of_mem (mem_singleton_self b)) )
  have by' : b≠y := fun e =>
    not_mem_used_of_mem hy h (e ▸ (mem_insert_of_mem (mem_singleton_self b)) )
  rcases claw a b x y ab xa.symm ya.symm bx by' xy with e|e|e
  · exact xb e.symm
  · exact yb e.symm
  · exact adj_unmatched_impossible G m hx hy e

theorem at_most_one_unmatched_neighbor_per_edge {M : Family V} (m : IsMaximum G M)
    (claw : ClawFreeTree.ClawFree G) {p : Finset V} (hp : p∈M)
    {x y : V} (hx : x∉used M) (hy : y∉used M)
    (ex : ∃ a∈p,G.Adj x a) (ey : ∃ b∈p,G.Adj y b) : x=y := by
  by_contra xy
  obtain ⟨a,b,ab,rfl⟩ := (edge_iff' G _).mp (m.1 hp)
  obtain ⟨u,hu,xu⟩ := ex
  obtain ⟨v,hv,yv⟩ := ey
  have rev : ({b,a}:Finset V)∈M := by rwa [pair_comm]
  have U : u=a ∨ u=b := by simpa using hu
  have W : v=a ∨ v=b := by simpa using hv
  rcases U with U|U <;> rcases W with W|W <;> subst u <;> subst v
  · exact two_unmatched_same_end G m claw hp ab hx hy xy xu yv
  · exact two_edge_augment_impossible G m hx hy xy hp ab.ne xu yv
  · exact two_edge_augment_impossible G m hx hy xy rev ab.ne.symm xu yv
  · exact two_unmatched_same_end G m claw rev ab.symm hx hy xy xu yv

def IsEdgeCover (F : Family V) : Prop := F⊆edges G ∧ used F=univ

theorem edge_cover_from_maximum {M : Family V} (m : IsMaximum G M)
    (no_iso : ∀ x,∃ y,G.Adj x y) :
    ∃ F : Family V, IsEdgeCover G F ∧ F.card≤M.card+(univ \ used M).card := by
  classical
  choose f e using no_iso
  let R : Finset V := univ \ used M
  let Q : Family V := R.image fun x=>{x,f x}
  have Qedge : Q⊆edges G := by
    intro q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    exact (edge_iff' G _).mpr ⟨x,f x,e x,rfl⟩
  refine ⟨M∪Q,⟨union_subset m.1 Qedge,?_⟩,?_⟩
  · apply eq_univ_iff_forall.mpr
    intro x
    by_cases h : x∈used M
    · obtain ⟨p,hp,xp⟩ := mem_used.mp h
      exact mem_used.mpr ⟨p,mem_union_left _ hp,xp⟩
    · have r : x∈R := mem_sdiff.mpr ⟨mem_univ _,h⟩
      exact mem_used.mpr ⟨{x,f x},mem_union_right _ (mem_image_of_mem _ r),mem_insert_self _ _⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem unmatched_le_matching_claw {M : Family V} (m : IsMaximum G M)
    (claw : ClawFreeTree.ClawFree G) (no_iso : ∀ x,∃ y,G.Adj x y) :
    (univ \ used M).card≤M.card := by
  classical
  let R : Finset V := univ \ used M
  have t (x : R) : ∃ p∈M,∃ y∈p,G.Adj x.val y := by
    obtain ⟨y,e⟩ := no_iso x
    have xu := (mem_sdiff.mp x.2).2
    have yu : y∈used M := by
      by_contra h
      exact adj_unmatched_impossible G m xu h e
    obtain ⟨p,hp,yp⟩ := mem_used.mp yu
    exact ⟨p,hp,y,yp,e⟩
  choose p hp hx using t
  let f (x : R) : M := ⟨p x,hp x⟩
  have inj : Function.Injective f := by
    intro x y eq
    have e : p x=p y := congrArg Subtype.val eq
    apply Subtype.ext
    exact at_most_one_unmatched_neighbor_per_edge G m claw (hp x)
      (mem_sdiff.mp x.2).2 (mem_sdiff.mp y.2).2 (hx x) (e.symm ▸ hx y)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem row5054 {M F : Family V} (m : IsMaximum G M)
    (f : IsEdgeCover G F) (minF : ∀ E, IsEdgeCover G E → F.card≤E.card)
    (bad : 2*M.card<F.card) : ¬ClawFreeTree.ClawFree G := by
  intro claw
  have no_iso (x : V) : ∃ y,G.Adj x y := by
    have u : x∈used F := f.2 ▸ mem_univ x
    obtain ⟨p,hp,xp⟩ := mem_used.mp u
    obtain ⟨a,b,e,rfl⟩ := (edge_iff' G _).mp (f.1 hp)
    rcases (show x=a ∨ x=b by simpa using xp) with rfl|rfl
    · exact ⟨b,e⟩
    · exact ⟨a,e.symm⟩
  obtain ⟨E,e,cap⟩ := edge_cover_from_maximum G m no_iso
  have min := minF E e
  have ub := unmatched_le_matching_claw G m claw no_iso
  omega

#print axioms row5054
end MaximumMatchingAugment
