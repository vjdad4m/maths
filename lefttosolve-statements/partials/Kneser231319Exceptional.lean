import Kneser231319UpperReduction

namespace OMA.S_mo_231319
open Finset
open scoped BigOperators

theorem independent_mono {S T : Finset Vertex} (hS : independent S) (hT : T ⊆ S) :
    independent T := by
  refine ⟨fun v hv => hS.1 v (hT hv),?_⟩
  intro a ha b hb
  exact hS.2 (hT ha) (hT hb)

/-- It suffices to eliminate exact size 223. The restriction to that size
eliminates the case where every fiber has cardinality four. -/
theorem one_exception_of_large {S : Finset Vertex} (hS : independent S) (hlarge : 223 ≤ S.card) :
    ∃ T ⊆ S, independent T ∧ T.card = 223 ∧
      ∃ B ∈ triples, (fiber T B).card = 3 ∧
        ∀ A ∈ triples, A ≠ B → (fiber T A).card = 4 := by
  obtain ⟨T,hTS,hT⟩ := exists_subset_card_eq hlarge
  have hi := independent_mono hS hTS
  refine ⟨T,hTS,hi,hT,?_⟩
  rcases near_max_profile hi hT.ge with hall | h
  · have hsum := sum_fiber_cards hi
    have he : (∑ A ∈ triples, (fiber T A).card) = 224 := by
      calc
        _ = ∑ _A ∈ triples, 4 := sum_congr rfl hall
        _ = _ := by simp [card_triples]
    omega
  · exact h

/-- The exceptional pair forbids both its elements as centers of the full
star associated with its complementary triple. -/
theorem exceptional_pair_forbid {S : Finset Vertex} (hS : independent S)
    {A B p : Finset (Fin 8)} (hA : A ∈ triples) (hAB : Disjoint A B)
    (hAp : Disjoint A p) (hp : p ∈ fiber S B)
    {x : Fin 8} (hstar : ∀ q, q.card = 2 ∧ Disjoint A q ∧ x ∈ q → q ∈ fiber S A) :
    x ∉ p := by
  intro hx
  have hb := mem_fiber.mp hp
  have ha := mem_fiber.mp (hstar p ⟨(hS.1 _ hb).2.1,hAp,hx⟩)
  have hne : (A,p) ≠ (B,p) := by
    intro he
    have h : A = B := congrArg Prod.fst he
    have h0 : A = ∅ := by simpa only [← h,disjoint_self,bot_eq_empty] using hAB
    have h3 := mem_triples.mp hA
    simp [h0] at h3
  exact hS.2 ha hb hne (Or.inr ⟨rfl,hAB⟩)

#print axioms one_exception_of_large
#print axioms exceptional_pair_forbid
end OMA.S_mo_231319
