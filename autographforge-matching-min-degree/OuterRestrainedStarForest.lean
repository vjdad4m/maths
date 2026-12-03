import OuterConnectedBasis
import RestrainedStarPlanar

namespace OuterRestrainedStarForest
open SimpleGraph MatchingTotal Finset
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open MaximumMatchingAugment.NonplanarRestrainedOrder
open MaximumMatchingAugment.RestrainedOrderExact

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem restrained_of_large_complement {D : Finset V} (ok : OuterConnected G D)
    [Nontrivial ↥({v : V | v∉D} : Set V)] : Restrained G D := by
  intro v off
  obtain ⟨x,xd,vx⟩ := (ok.1 v).resolve_left off
  obtain ⟨y,e⟩ := ok.2.preconnected.exists_adj_of_nontrivial ⟨v,off⟩
  exact ⟨⟨x,xd,vx⟩,⟨y.val,y.prop,e⟩⟩

/-- If the outer-connected number is defined, it is strictly smaller
than the restrained number exactly for star forests. -/
theorem difference_iff (valid : ∃ D,OuterConnected G D) :
    outerNumber G<number G ↔ EndsInLeaf G := by
  classical
  have min : ∃ D : Finset V,D.card=outerNumber G ∧ OuterConnected G D := by
    obtain ⟨D,h⟩ := valid
    apply Nat.sInf_mem (s:={n | ∃ D : Finset V,D.card=n ∧ OuterConnected G D})
    exact ⟨D.card,D,rfl,h⟩
  obtain ⟨D,d,ok⟩ := min
  have con : Nonempty {v // v∉D} := ok.2.nonempty
  have sz : Fintype.card {v // v∉D}=(Dᶜ : Finset V).card :=
    Fintype.card_congr ⟨fun x=>⟨x.val,mem_compl.mpr x.prop⟩,fun x=>⟨x.val,mem_compl.mp x.prop⟩,
      fun _=>rfl,fun _=>rfl⟩ |>.trans (Fintype.card_coe (Dᶜ : Finset V))
  have pos : 0<(Dᶜ : Finset V).card := sz ▸ Fintype.card_pos_iff.mpr con
  have full : number G≤Fintype.card V :=
    Nat.sInf_le (s:={n | ∃ S : Finset V,S.card=n ∧ Restrained G S})
      ⟨univ,card_univ,fun v off=>(off (mem_univ v)).elim⟩
  constructor
  · intro h
    have small : (Dᶜ : Finset V).card≤1 := by
      by_contra! hbig
      have : Nontrivial ↥({v : V | v∉D} : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (sz.symm ▸ hbig)
      have q : number G≤D.card :=
        Nat.sInf_le (s:={n | ∃ S : Finset V,S.card=n ∧ Restrained G S})
          ⟨D,rfl,restrained_of_large_complement G ok⟩
      omega
    rw [card_compl] at pos small
    have cap := card_le_univ D
    exact (order_iff G).mp (by omega)
  · intro leaf
    have eq := (order_iff G).mpr leaf
    rw [card_compl] at pos
    omega

/-- One theorem proves all normalized catalogue entries 5370–5384. -/
theorem rows5370_through_5384 (valid : ∃ D,OuterConnected G D)
    (lt : outerNumber G<number G) :
    G.Colorable 2 ∧ BookTail.Chordal G ∧ BookTail.Planar G ∧ G.CliqueFree 4 ∧
      (∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c) ∧
      ¬∃ f : Fin 4 ↪ V,∀ a b,G.Adj (f a) (f b) ↔ (pathGraph 4).Adj a b :=
  rows5287_through_5300 G ((order_iff G).mpr ((difference_iff G valid).mp lt))

#print axioms difference_iff
#print axioms rows5370_through_5384
end OuterRestrainedStarForest
