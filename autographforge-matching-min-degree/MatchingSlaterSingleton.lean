import MatchingDominates

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

/-- If the catalogue admits a one-vertex connected graph, both
nontriviality hypotheses in the Slater consequences are necessary. -/
theorem singleton_sharp :
    let G : SimpleGraph Unit := ⊥
    IsMaximum G (∅ : Family Unit) ∧ SlaterResidue.slaterNumber G = 1 ∧ G.IsTree := by
  dsimp
  let G : SimpleGraph Unit := ⊥
  have E : edges G=∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp=>?_
    obtain ⟨x,y,a,_⟩ := (edge_iff' G _).mp hp
    exact a
  change IsMaximum G ∅ ∧ SlaterResidue.slaterNumber G=1 ∧ G.IsTree
  have w : SlaterResidue.SlaterWitness G (univ : Finset Unit) := by
    simp [SlaterResidue.SlaterWitness]
  have hw : ∃ n, ∃ S : Finset Unit, S.card=n ∧ SlaterResidue.SlaterWitness G S :=
    ⟨1,univ,by simp,w⟩
  have le : SlaterResidue.slaterNumber G≤1 :=
    Nat.sInf_le (s:={n | ∃ S : Finset Unit, S.card=n ∧ SlaterResidue.SlaterWitness G S})
      ⟨univ,by simp,w⟩
  have mem : ∃ S : Finset Unit, S.card=SlaterResidue.slaterNumber G ∧
      SlaterResidue.SlaterWitness G S :=
    Nat.sInf_mem hw
  obtain ⟨S,hs,sw⟩ := mem
  have hn : S.card≠0 := by
    intro z
    have e := card_eq_zero.mp z
    simp [SlaterResidue.SlaterWitness,e] at sw
  refine ⟨⟨empty_subset _,by simp [Matching],?_⟩,by omega,?_⟩
  · intro N h _
    rw [E] at h
    simp [subset_empty.mp h]
  · exact ⟨connected_bot_iff.mpr ⟨inferInstance,inferInstance⟩,isAcyclic_bot⟩

#print axioms singleton_sharp
end MaximumMatchingAugment
