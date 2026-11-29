import CardinalityEightSixTriplesResidual
import CardinalityEightSixTriplesGeometry
import CardinalityEightSixMulti

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Cardinality-weighted union-closed inequality on an eight-element support
with no singleton or pair and at most six triples. -/
theorem cardinalityWeighted_eight_at_most_six_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 6) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h7 : ∃ A ∈ F, A.card = 7
  · exact cardinalityWeighted_eight_six_triples_with_seven F U htop hU hsub hu hshort hT h7
  by_cases ht5 : (F.filter (fun A => A.card = 3)).card ≤ 5
  · exact cardinalityWeighted_eight_at_most_five_triples F U htop hU hsub hu hshort ht5
  have hn7 : ∀ A ∈ F, A.card ≠ 7 := fun A hA he => h7 ⟨A,hA,he⟩
  by_contra hfail
  let D := F.filter (fun A => A.card = 4)
  let R := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  have hD (A : Finset V) (hA : A ∈ D) : A.card = 4 := (mem_filter.mp hA).2
  have hR (A : Finset V) (hA : A ∈ R) : A.card = 5 := (mem_filter.mp hA).2
  have hun (A : Finset V) (hA : A ∈ D) (B : Finset V) (hB : B ∈ D) (hne : A ≠ B) :
      A ∪ B = U ∨ A ∪ B ∈ R ∨ A ∪ B ∈ S := by
    have hf := hu A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
    have hs := hsub _ hf
    have hle := card_le_card hs
    have hx := hn7 _ hf
    have hp : 5 ≤ (A ∪ B).card := by
      by_contra h
      have aa : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by have := hD A hA; omega)
      have bb : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by have := hD B hB; omega)
      exact hne (aa.trans bb.symm)
    rcases (show (A ∪ B).card = 5 ∨ (A ∪ B).card = 6 ∨ (A ∪ B).card = 8 by omega) with j|j|j
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hf,j⟩))
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hf,j⟩))
    · exact Or.inl (eq_of_subset_of_card_le hs (by omega))
  have unionClass (A : Finset V) (hA : A ∈ F) (B : Finset V) (hB : B ∈ F)
      (hlarge : 6 ≤ (A ∪ B).card) : A ∪ B = U ∨ A ∪ B ∈ S := by
    have hf := hu A hA B hB
    have hs := hsub _ hf
    have hle := card_le_card hs
    have hn := hn7 _ hf
    by_cases he : (A ∪ B).card = 6
    · exact Or.inr (mem_filter.mpr ⟨hf,he⟩)
    · exact Or.inl (eq_of_subset_of_card_le hs (by omega))
  have sprop (A : Finset V) (ha : A ∈ S) : A.card = 6 := (mem_filter.mp ha).2
  have RR (A : Finset V) (hA : A ∈ R) (B : Finset V) (hB : B ∈ R) (hne : A ≠ B) :
      A ∪ B = U ∨ A ∪ B ∈ S := by
    have hl := card_union_gt_of_same_card A B ((hR A hA).trans (hR B hB).symm) hne
    have h5 := hR A hA
    exact unionClass A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 (by omega)
  have SS (A : Finset V) (hA : A ∈ S) (B : Finset V) (hB : B ∈ S) (hne : A ≠ B) :
      A ∪ B = U := by
    have hl := card_union_gt_of_same_card A B ((sprop A hA).trans (sprop B hB).symm) hne
    have h6 := sprop A hA
    exact (unionClass A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 (by omega)).resolve_right
      (fun h => by have := sprop _ h; omega)
  have res := cardinalityWeighted_eight_six_triples_remaining F U htop hU hsub hu hshort hT hn7 hfail
  change (S.card = 0 ∨
      (S.card = 1 ∧ 5 ≤ D.card ∧ R.card ≤ 5 ∧ (D.card ≤ 6 → R.card = 0) ∧
        (D.card > 6 → (if R.card = 0 then 3 else R.card.choose 2 + (6-R.card)) < D.card)) ∨
      (2 ≤ S.card ∧ S.card ≤ 3 ∧ 11 ≤ D.card ∧ R.card ≤ 3)) at res
  rcases res with s0 | ⟨s1,q5,r5,if6,if7⟩ | ⟨_,s3,q11,r3⟩
  · have sEmpty := card_eq_zero.mp s0
    exact hfail (cardinalityWeighted_eight_six_triples_no_large F U htop hU hsub hu hshort
      (by omega) (fun A hA => ⟨fun h6 => by
        have hi : A ∈ S := mem_filter.mpr ⟨hA,h6⟩
        simp [sEmpty] at hi, hn7 A hA⟩))
  · obtain ⟨C,hSC⟩ := card_eq_one.mp s1
    have hc : C.card = 6 := sprop C (by simp [hSC])
    have geom := fourFamily_one_six_rank_budget D R U C hU hc r5 hD hR
      (fun A hA X hX hne => by simpa [hSC] using RR A hA X hX hne)
      (fun A hA X hX hne => by simpa [hSC] using hun A hA X hX hne)
    rcases geom with inside | ⟨outside, hr0⟩
    · by_cases hq : D.card ≤ 6
      · have eq := if6 hq
        rw [eq,if_pos rfl] at inside
        omega
      · have w := if7 (by omega)
        omega
    · have w := hr0 (if6 outside)
      omega
  · have w := fourFamily_small_six_layer D R S U hU s3 r3 hD hR sprop hun RR SS
    omega

#print axioms cardinalityWeighted_eight_at_most_six_triples

end UnionClosedBoundary
