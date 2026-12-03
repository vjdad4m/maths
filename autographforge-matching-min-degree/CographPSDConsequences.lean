import CographPSD
import MaximumMatchingAugment

namespace CographPSDConsequences
open SimpleGraph MatchingTotal Finset
open CographPSD (coverNumber psdNumber VertexCover)
open private extend matching_le_max from MatchingTotal
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem matching_cover : maxMatch G≤coverNumber G := by
  classical
  have ex : {n | ∃ S : Finset V,S.card=n ∧ VertexCover G S}.Nonempty :=
    ⟨_,univ,rfl,fun _ _ _=>.inl (mem_univ _)⟩
  obtain ⟨S,sz,g⟩ := Nat.sInf_mem ex
  change S.card=coverNumber G at sz
  rw [←sz]
  unfold maxMatch
  apply Finset.sup_le
  intro M hm
  obtain ⟨me,mat⟩ := mem_filter.mp hm
  have existsV (m : M) : ∃ v : S,v.val∈m.val := by
    obtain ⟨a,b,e,eq⟩ := (MaximumMatchingAugment.edge_iff' G m.val).mp ((mem_powerset.mp me) m.prop)
    rcases g a b e with ah|bh
    · exact ⟨⟨a,ah⟩,eq.symm ▸ mem_insert_self _ _⟩
    · exact ⟨⟨b,bh⟩,eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  choose f hf using existsV
  have inject : Function.Injective f := by
    intro m n e
    by_contra ne
    have q : m.val≠n.val := fun e=>ne (Subtype.ext e)
    exact Finset.disjoint_left.mp (mat m.val m.prop n.val n.prop q)
      (hf m) (e.symm ▸ hf n)
  have size := Fintype.card_le_of_injective f inject
  simpa only [Fintype.card_coe] using size

theorem maximal_le_maximum : minMaxMatch G≤maxMatch G := by
  have ne (e : Finset V) (h : e∈edges G) : e.Nonempty := by
    obtain ⟨a,b,_,rfl⟩ := (MaximumMatchingAugment.edge_iff' G e).mp h
    exact ⟨a,mem_insert_self _ _⟩
  have empty : Matching (∅ : Family V) := by simp [Matching]
  obtain ⟨M,_,m⟩ := extend (edges G) ∅ ne (empty_subset _) empty
  have a : minMaxMatch G≤M.card :=
    Nat.sInf_le (s:={n | ∃ N : Family V,MaxMatching (edges G) N ∧ N.card=n}) ⟨M,m,rfl⟩
  exact a.trans (matching_le_max G m.1 m.2.1)

theorem row5421 (h : psdNumber G<maxMatch G) : ¬CographPSD.Cograph G :=
  fun cog=>((matching_cover G).trans (CographPSD.normalized_117 cog)).not_gt h

theorem row5422 (h : psdNumber G<minMaxMatch G) : ¬CographPSD.Cograph G :=
  row5421 G (h.trans_le (maximal_le_maximum G))

theorem row5424 (h : psdNumber G<CographPSD.forcingNumber G 2) : ¬∀ v,G.degree v≤3 :=
  fun cap=>(CographPSD.normalized_472 G cap).not_gt h

theorem row5425 (h : psdNumber G<coverNumber G) : ¬CographPSD.Cograph G :=
  fun cog=>(CographPSD.normalized_117 cog).not_gt h

#print axioms row5421
#print axioms row5422
#print axioms row5424
#print axioms row5425
end CographPSDConsequences
