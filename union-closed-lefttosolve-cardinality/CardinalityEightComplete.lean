import CardinalityEightSmallSexticOrbits
import CardinalityEightThreeSevenLargeScore

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The order-eight weighted union-closed inequality with no restriction
on the numbers of triples, quartics, quintics, sextics, or seven-sets. -/
theorem cardinalityWeighted_exact_eight_no_short
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  by_cases hS3 : S.card ≤ 3
  · exact cardinalityWeighted_eight_at_most_three_sixes F U htop hU hsub hu hmin hS3
  by_cases hE1 : E.card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_seven F U htop hU hsub hu hmin hE1
  by_cases hE2 : E.card = 2
  · exact cardinalityWeighted_eight_exactly_two_sevens F U htop hU hsub hu hmin hE2
  by_cases hE3 : E.card = 3
  · by_cases hS5 : 5 ≤ S.card
    · exact cardinalityWeighted_eight_three_sevens_many_sixes F U htop hU hsub hu hmin hE3 hS5
    have hS4 : S.card = 4 := by omega
    exact cardinalityWeighted_eight_small_sextic_orbits F U htop hU hsub hu hmin
      (show 4 ≤ S.card by omega) (show S.card ≤ 8 by omega) (Or.inl ⟨hS4,hE3.ge⟩)
  have hE4 : 4 ≤ E.card := by omega
  by_cases hS8 : S.card ≤ 8
  · exact cardinalityWeighted_eight_small_sextic_orbits F U htop hU hsub hu hmin
      (show 4 ≤ S.card by omega) hS8 (Or.inr hE4)
  apply cardinalityWeighted_eight_dense_incidence F U htop hU hsub hu hmin
  change 7 ≤ E.card ∨ E.card = 6 ∧ 5 ≤ S.card ∨ E.card = 5 ∧ 7 ≤ S.card ∨ E.card = 4 ∧ 9 ≤ S.card
  omega

/-- MO 490051 for every union-closed family on at most eight used points,
including families containing singletons or pairs. -/
theorem cardinalityWeighted_eight (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hU : (F.biUnion id).card ≤ 8) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h7 : (F.biUnion id).card ≤ 7
  · exact cardinalityWeighted_seven F hne hu h7
  have h8 : (F.biUnion id).card = 8 := by omega
  by_cases h1 : ∃ x : V, ({x} : Finset V) ∈ F
  · obtain ⟨x,hx⟩ := h1
    apply cardinalityWeighted_toggle F {x} x hx (by simp) hu
    intro B hB
    simpa using (mem_filter.mp hB).2
  by_cases h2 : ∃ x y : V, x ≠ y ∧ ({x,y} : Finset V) ∈ F
  · obtain ⟨x,y,hxy,hp⟩ := h2
    exact cardinalityWeighted_of_pair F hxy hp hu
  have hm (S : Finset (Finset V)) (hSF : S ⊆ F) (hS : S.Nonempty) : S.biUnion id ∈ F := by
    induction S using Finset.induction_on with
    | empty => simp at hS
    | insert A S _ ih =>
      rw [biUnion_insert]
      by_cases hh : S.Nonempty
      · exact hu A (hSF (mem_insert_self A S)) _ (ih (subset_insert _ _ |>.trans hSF) hh)
      · have eq : S = ∅ := not_nonempty_iff_eq_empty.mp hh
        simpa [eq] using hSF (mem_insert_self A S)
  obtain ⟨A,hA,_⟩ := hne
  have htop := hm F Subset.rfl ⟨A,hA⟩
  have hsub (A : Finset V) (hA : A ∈ F) : A ⊆ F.biUnion id := subset_biUnion_of_mem id hA
  apply cardinalityWeighted_exact_eight_no_short F _ htop h8 hsub hu
  intro B hB hBne
  have hpos := card_pos.mpr hBne
  by_contra h
  rcases (show B.card = 1 ∨ B.card = 2 by omega) with hc | hc
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    exact h1 ⟨x,hB⟩
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    exact h2 ⟨x,y,hxy,hB⟩

#print axioms cardinalityWeighted_exact_eight_no_short
#print axioms cardinalityWeighted_eight
end UnionClosedBoundary
