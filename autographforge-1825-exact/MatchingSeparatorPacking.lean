import MatchingBranchPacking

namespace MatchingSeparatorPacking
open Finset SimpleGraph
open private pair_card from MatchingTotal
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem cap {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) (B : I→Finset V)
    (classes : ∀ p∈MatchingTotal.edges G,¬Disjoint p K ∨ ∃ i,p⊆B i)
    (M : MatchingTotal.Family V) (sub : M⊆MatchingTotal.edges G)
    (mat : MatchingTotal.Matching M) :
    M.card≤K.card+∑ i : I,(B i).card/2 := by
  classical
  let H := M.filter (fun p=>¬Disjoint p K)
  let F (i : I) := M.filter (fun p=>p⊆B i)
  have Hcard : H.card≤K.card := by
    have pick (p : H) : ∃ v : K,v.val∈p.val := by
      obtain ⟨v,vp,vK⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp p.prop).2
      exact ⟨⟨v,vK⟩,vp⟩
    choose cast contain using pick
    have inj : Function.Injective cast := by
      intro p q h
      apply Subtype.ext
      by_contra z
      have gp := contain p
      have gq := contain q
      rw [←h] at gq
      exact (Finset.disjoint_left.mp (mat p.val (mem_filter.mp p.prop).1 q.val
        (mem_filter.mp q.prop).1 z)) gp gq
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective cast inj
  have Fc (i : I) : (F i).card≤(B i).card/2 := by
    have u : (F i).biUnion id⊆B i := by
      intro v hv
      obtain ⟨p,hp,hv'⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hp).2 hv'
    have le := card_le_card u
    have dis : (F i : Set (Finset V)).PairwiseDisjoint id :=
      fun a ha b hb e=>mat a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 e
    rw [card_biUnion dis] at le
    simp only [id_eq] at le
    have count (p : Finset V) (hp : p∈F i) : p.card=2 :=
      pair_card G (sub (mem_filter.mp hp).1)
    rw [sum_congr rfl count,sum_const,Nat.nsmul_eq_mul] at le
    omega
  have all : M⊆H∪univ.biUnion F := by
    intro p pm
    rcases classes p (sub pm) with t|⟨i,r⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨pm,t⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨pm,r⟩⟩)
  have le := (card_le_card all).trans (card_union_le H (univ.biUnion F))
  have nn := card_biUnion_le (s:=(univ : Finset I)) (t:=F)
  have ss : (∑ i : I,(F i).card)≤∑ i : I,(B i).card/2 := sum_le_sum (fun i _=>Fc i)
  omega

#print axioms cap
end MatchingSeparatorPacking
