import CardinalityNineSexticPairGeometry
import CardinalityNineMultiSexticsTables

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- At least two octics and at least two sextics, with no seven-set.
The board uses two chosen sextics only; any number of further sextics is
allowed. All patterns of their omitted triples and the octic markers
are checked. -/
theorem cardinalityWeighted_nine_multiple_octics_multiple_sixes_no_seven
    (F : Finset (Finset V)) (U D E : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hD : D ∈ F) (hE : E ∈ F) (d6 : D.card = 6) (e6 : E.card = 6) (diff : D ≠ E)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (noSeven : ∀ A ∈ F, A.card ≠ 7)
    (hO : 2 ≤ (F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  obtain ⟨t,p,q,r,f,lim,rank,surj,join,inj,ed,ee,good,octics⟩ :=
    encode_nine_two_sextics_with_exact_octics F U D E hU hD hE d6 e6 diff hsub hu noSeven hO
  let H := pairSexticHigh t p q r
  have eU : f U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have known : H.toFinset ⊆ F.image f := by
    intro a ha
    have ha := List.mem_toFinset.mp ha
    simp only [H,pairSexticHigh,List.mem_cons] at ha
    rcases ha with h|h|h|h
    · rw [h,← eU]; exact mem_image_of_mem _ htop
    · rw [h,← ed]; exact mem_image_of_mem _ hD
    · rw [h,← ee]; exact mem_image_of_mem _ hE
    · obtain ⟨B,hB,rfl⟩ := mem_image.mp ((octics a).mp h)
      exact mem_image_of_mem _ (mem_filter.mp hB).1
  refine profileCertificate_sound F U f hsub hu hmin lim rank surj join inj H
    (pairSexticAllowed H) true _ _ ?_ (by simp) known (pairSexticChecked t p q r good)
  intro A ha
  have rA := rank _ (hsub _ ha)
  by_cases h : A.card ≤ 6
  · simp [pairSexticAllowed,rA,h]
  have B := (card_le_card (hsub _ ha)).trans_eq hU
  have := noSeven _ ha
  rcases (show A.card = 8 ∨ A.card = 9 by omega) with k|k
  · have a := (octics (f A)).mpr (mem_image_of_mem f (mem_filter.mpr ⟨ha,k⟩))
    simp [H,pairSexticAllowed,pairSexticHigh,a]
  · have e := widthTop _ (lim A) (rA.trans k)
    simp [H,pairSexticAllowed,pairSexticHigh,e]

#print axioms cardinalityWeighted_nine_multiple_octics_multiple_sixes_no_seven
end UnionClosedBoundary
