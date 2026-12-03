import SingleEdgePlanar

namespace MaximumMatchingAugment.IndependenceOrderPlanar
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rows5322_5323 (cap : Fintype.card V≤G.indepNum+2) :
    G.CliqueFree 4 ∧ BookTail.Planar G := by
  classical
  obtain ⟨S,ind⟩ := G.exists_isNIndepSet_indepNum
  have rem : (Sᶜ : Finset V).card≤2 := by rw [card_compl,ind.card_eq]; omega
  have k4 : G.CliqueFree 4 := by
    intro K c
    have common : (K∩S).card≤1 := by
      by_contra! h
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
      have ⟨xK,xS⟩ := mem_inter.mp hx
      have ⟨yK,yS⟩ := mem_inter.mp hy
      exact ind.isIndepSet xS yS ne (c.isClique xK yK ne)
    have h : (K\S).card≤(Sᶜ : Finset V).card :=
      card_le_card (fun _ x=>mem_compl.mpr (mem_sdiff.mp x).2)
    have C := card_sdiff_add_card_inter K S
    rw [c.card_eq] at C
    omega
  refine ⟨k4,?_⟩
  by_cases has : ∃ a b,G.Adj a b
  · obtain ⟨a,b,e⟩ := has
    have enough : 2≤Fintype.card V := by
      have h := card_le_univ ({a,b}:Finset V)
      rwa [card_pair e.ne] at h
    obtain ⟨R,sub,eq⟩ := exists_subset_card_eq (show Fintype.card V-2≤S.card by rw [ind.card_eq]; omega)
    have size : (Rᶜ:Finset V).card=2 := by rw [card_compl,eq]; omega
    obtain ⟨a',b',ne,cover⟩ := card_eq_two.mp size
    refine ⟨SingleEdgePlanar.draw ne (fun x y edge=>?_ )⟩
    have hit : x∈Rᶜ ∨ y∈Rᶜ := by
      by_contra! no
      exact ind.isIndepSet (sub (not_not.mp (fun h=>no.1 (mem_compl.mpr h))))
        (sub (not_not.mp (fun h=>no.2 (mem_compl.mpr h)))) edge.ne edge
    rw [cover] at hit
    simpa [or_assoc] using hit
  · have m : MaxMatching (edges G) (∅ : Family V) := by
      refine ⟨empty_subset _,by simp [Matching],?_⟩
      intro q h
      obtain ⟨a,b,e,_⟩ := (edge_iff' G _).mp h
      exact (has ⟨a,b,e⟩).elim
    exact SingleEdgePlanar.row5223 G m (by simp)

#print axioms rows5322_5323
end MaximumMatchingAugment.IndependenceOrderPlanar
