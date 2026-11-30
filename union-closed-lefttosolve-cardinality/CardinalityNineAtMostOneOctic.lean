import CardinalityNineNoEight
import CardinalityNineOneOctic
import CardinalityNineSeveralOuterSevens
import CardinalityNineSingleOuterSeven

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The nine-point cardinality-weighted union-closed inequality whenever
at most one member has size eight. This covers every smaller family too,
using the separate eight-point theorem. -/
theorem cardinalityWeighted_nine_at_most_one_octic
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hO1 : (F.filter (fun A => A.card = 8)).card ≤ 1) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card = 1 ∨ A.card = 2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A ∈ F) (hn : A.Nonempty) : 3 ≤ A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  by_cases o : ∃ A ∈ F, A.card = 8
  swap
  · exact cardinalityWeighted_nine_no_eight F U htop hU hsub hu (fun A hA a8 => o ⟨A,hA,a8⟩)
  obtain ⟨O,hO,o8⟩ := o
  have mO : O ∈ F.filter (fun A => A.card = 8) := mem_filter.mpr ⟨hO,o8⟩
  have uniq (A : Finset V) (ha : A ∈ F) (a8 : A.card = 8) : A = O :=
    (card_le_one.mp hO1) A (mem_filter.mpr ⟨ha,a8⟩) O mO
  have C := card_sdiff_of_subset (hsub _ hO)
  rw [hU,o8] at C
  obtain ⟨x,hx⟩ := card_eq_one.mp C
  let E := F.filter (fun A => A.card = 7 ∧ x ∈ A)
  by_cases m : 2 ≤ E.card
  · exact cardinalityWeighted_nine_unique_octic_many_outer_sevens F U O x
      htop hU hO o8 hx hsub hu hmin uniq m
  by_cases e1 : E.card = 1
  · obtain ⟨D,eq⟩ := card_eq_one.mp e1
    have hD : D ∈ E := by rw [eq]; exact mem_singleton_self _
    obtain ⟨hDF,d7,xD⟩ := mem_filter.mp hD
    refine cardinalityWeighted_nine_unique_octic_single_outer_seven F U O D x
      htop hU hO o8 hx hDF d7 xD hsub hu hmin uniq ?_
    intro A ha a7 xa
    have e : A ∈ E := mem_filter.mpr ⟨ha,a7,xa⟩
    rwa [eq,mem_singleton] at e
  refine cardinalityWeighted_nine_unique_octic_no_outer_seven F U O
    htop hU hO o8 hsub hu hmin uniq ?_
  intro A ha a7 z hz
  by_contra! hn
  have e : z = x := mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hsub _ ha hz,hn⟩)
  have az : A ∈ E := mem_filter.mpr ⟨ha,a7,e ▸ hz⟩
  have e0 : E.card = 0 := by omega
  rw [card_eq_zero.mp e0] at az
  exact notMem_empty _ az

#print axioms cardinalityWeighted_nine_at_most_one_octic
end UnionClosedBoundary
