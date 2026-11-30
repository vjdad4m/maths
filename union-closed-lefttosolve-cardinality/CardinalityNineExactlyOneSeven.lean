import CardinalityNineAtMostOneOctic
import CardinalityNineOneSeptNoSix
import CardinalityNineOneSeptOneSix
import CardinalityNineOneSeptInnerSixes
import CardinalityNineOneSeptOuterSixes

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- All nine-point families with exactly one seven-element member. -/
theorem cardinalityWeighted_nine_exactly_one_seven
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (one : (F.filter (fun A => A.card = 7)).card = 1) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let O := F.filter (fun A => A.card = 8)
  by_cases e8 : O.card ≤ 1
  · exact cardinalityWeighted_nine_at_most_one_octic F U htop hU hsub hu e8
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
  let Q := F.filter (fun A => A.card = 7)
  have e : Q.card = 1 := one
  obtain ⟨D,eD⟩ := card_eq_one.mp e
  have D0 : D ∈ Q := by rw [eD]; exact mem_singleton_self _
  obtain ⟨hD,d7⟩ := mem_filter.mp D0
  have oneD (A : Finset V) (hA : A ∈ F) (a7 : A.card = 7) : A = D := by
    have q : A ∈ Q := mem_filter.mpr ⟨hA,a7⟩
    rwa [eD,mem_singleton] at q
  have o2 : 2 ≤ O.card := by omega
  let S := F.filter (fun A => A.card = 6)
  by_cases s0 : S.card = 0
  · apply cardinalityWeighted_nine_multiple_octics_one_seven_no_six F U D htop hU hD d7
      hsub hu hmin _ oneD o2
    intro A hA a6
    have e : A ∈ S := mem_filter.mpr ⟨hA,a6⟩
    rw [card_eq_zero.mp s0] at e
    exact notMem_empty _ e
  by_cases s1 : S.card = 1
  · obtain ⟨A,eA⟩ := card_eq_one.mp s1
    have A0 : A ∈ S := by rw [eA]; exact mem_singleton_self _
    obtain ⟨hA,a6⟩ := mem_filter.mp A0
    refine cardinalityWeighted_nine_multiple_octics_one_seven_one_six F U D A htop hU hD d7
      hA a6 hsub hu hmin ?_ oneD o2
    intro B hB b6
    have e : B ∈ S := mem_filter.mpr ⟨hB,b6⟩
    rwa [eA,mem_singleton] at e
  have s2 : 2 ≤ S.card := by omega
  by_cases all : ∀ A ∈ F, A.card = 6 → A ⊆ D
  · exact cardinalityWeighted_nine_one_seven_all_sixes_inside F U D htop hU hD d7
      hsub hu hmin all oneD o2 s2
  push Not at all
  obtain ⟨A,hA,a6,out⟩ := all
  exact cardinalityWeighted_nine_one_seven_some_six_outside F U D A htop hU hD d7
    hA a6 out hsub hu hmin oneD o2 s2

#print axioms cardinalityWeighted_nine_exactly_one_seven
end UnionClosedBoundary
