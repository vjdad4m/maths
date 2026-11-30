import CardinalitySmall

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A nonempty set absent from a finite union-closed family has an element
which appears in none of the family members contained in it. Conversely,
such an uncovered element precludes membership. -/
theorem missing_union_has_uncovered_point
    (F : Finset (Finset V)) (B : Finset V) (hn : B.Nonempty)
    (hu : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F) :
    B ∉ F ↔ ∃ x ∈ B, ∀ A ∈ F, A ⊆ B → x ∉ A := by
  classical
  constructor
  swap
  · rintro ⟨x,hx,notCover⟩ hB
    exact notCover B hB Subset.rfl hx
  intro hb
  let G := F.filter (fun A => A ⊆ B)
  have Gsub : G ⊆ F := filter_subset _ _
  have bigIn (S : Finset (Finset V)) (hS : S ⊆ F) (hn : S.Nonempty) :
      S.biUnion id ∈ F := by
    induction S using Finset.induction_on with
    | empty => simp at hn
    | insert A S _ ih =>
      rw [biUnion_insert]
      by_cases hs : S.Nonempty
      · exact hu _ (hS (mem_insert_self ..)) _ (ih ((subset_insert ..).trans hS) hs)
      · have he := not_nonempty_iff_eq_empty.mp hs
        simpa [he] using hS (mem_insert_self A S)
  let W := G.biUnion id
  have sub : W ⊆ B := by
    intro x hx
    obtain ⟨A,ha,hxA⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp ha).2 hxA
  have wne : W ≠ B := by
    intro w
    by_cases hg : G.Nonempty
    · exact hb (w ▸ bigIn G Gsub hg)
    · have eg := not_nonempty_iff_eq_empty.mp hg
      have eb : B = ∅ := by rw [← w]; simp [W,eg]
      exact (not_nonempty_iff_eq_empty.mpr eb) hn
  have wmiss : ¬ B ⊆ W := fun he => wne (Subset.antisymm sub he)
  obtain ⟨x,hx,wx⟩ := not_subset.mp wmiss
  refine ⟨x,hx,?_⟩
  intro A ha hA xx
  exact wx (mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨ha,hA⟩,xx⟩)

/-- If the coatom omitting `x` is absent, some other point witnesses an
implication: every family member containing that point contains `x`. -/
theorem missing_coatom_has_prerequisite
    (F : Finset (Finset V)) (U : Finset V) (x : V)
    (ht : (U.erase x).Nonempty)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hm : U.erase x ∉ F) :
    ∃ y ∈ U, y ≠ x ∧ ∀ A ∈ F, y ∈ A → x ∈ A := by
  obtain ⟨y,hy,hycov⟩ := (missing_union_has_uncovered_point F (U.erase x) ht hu).mp hm
  obtain ⟨hyx,hyu⟩ := mem_erase.mp hy
  refine ⟨y,hyu,hyx,?_⟩
  intro A hA hya
  by_contra! hxa
  have aSub : A ⊆ U.erase x := by
    intro z hz
    exact mem_erase.mpr ⟨fun e => hxa (e ▸ hz),hsub _ hA hz⟩
  exact hycov _ hA aSub hya

/-- It suffices to test witnesses at the more frequent endpoint of a
membership implication; the pointwise weighted score cannot decrease. -/
theorem score_mono_of_prerequisite (F : Finset (Finset V)) (x y : V)
    (h : ∀ A ∈ F, y ∈ A → x ∈ A) : score F y ≤ score F x := by
  classical
  unfold score
  apply sum_le_sum
  intro A hA
  by_cases hy : y ∈ A
  · simp [contribution,hy,h _ hA hy]
  by_cases hx : x ∈ A
  · simp [contribution,hy,hx]
    omega
  · simp [contribution,hy,hx]

#print axioms missing_union_has_uncovered_point
#print axioms missing_coatom_has_prerequisite
#print axioms score_mono_of_prerequisite
end UnionClosedBoundary
