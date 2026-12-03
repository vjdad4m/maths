import CardinalityTwelveNineTiedThreeNoCoreTriples
import CardinalityTwelveNineTiedThreeCoreTriple
import CardinalityTwelveNineTiedThreeRootPart0
import CardinalityTwelveNineTiedThreeRootPart1
import CardinalityTwelveNineTiedThreeRootPart2
import CardinalityTwelveNineTiedThreeRootPart3
import CardinalityTwelveNineTiedThreeRootPart4
import CardinalityTwelveNineTiedThreeRootPart5
import CardinalityTwelveNineTiedThreeRootPart6
import CardinalityTwelveNineTiedThreeRootPart7
import CardinalityTwelveNineTiedThreeRootPart8
import CardinalityTwelveNineTiedThreeRootPart9
import CardinalityTwelveNineTiedThreeRootPart10
import CardinalityTwelveNineTiedThreeRootPart11

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem appendOK {L R : List (ℕ × MaskRewire 12)}
    (hL : ∀ b∈L, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape [] 7 b)
    (hR : ∀ b∈R, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape [] 7 b) :
    ∀ b∈L++R, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape [] 7 b := by
  intro b h
  rcases List.mem_append.mp h with hl|hr
  · exact hL b hl
  · exact hR b hr

private theorem rootOK : ∀ b∈cardinalityTwelveNineTiedThreeRootWires,
    orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape [] 7 b :=
  appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (cardinalityTwelveNineTiedThreeRootOK0)
    cardinalityTwelveNineTiedThreeRootOK1)
    cardinalityTwelveNineTiedThreeRootOK2)
    cardinalityTwelveNineTiedThreeRootOK3)
    cardinalityTwelveNineTiedThreeRootOK4)
    cardinalityTwelveNineTiedThreeRootOK5)
    cardinalityTwelveNineTiedThreeRootOK6)
    cardinalityTwelveNineTiedThreeRootOK7)
    cardinalityTwelveNineTiedThreeRootOK8)
    cardinalityTwelveNineTiedThreeRootOK9)
    cardinalityTwelveNineTiedThreeRootOK10)
    cardinalityTwelveNineTiedThreeRootOK11

private def root : ShapeUnsat 12 cardinalityTwelveNineTiedThreeNoCoreTriplesShape [] :=
  .orbit 7 cardinalityTwelveNineTiedThreeRootWires rootOK
    cardinalityTwelveNineTiedThreeNoCoreTriplesNode0 cardinalityTwelveNineTiedThreeCoreTripleNode0

/-- The nine independently omitted singleton points and one tied triple
case of the twelve-point cardinality-weighted inequality. -/
theorem cardinalityWeighted_twelve_nine_tied_three {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V) (E : OmissionShapeEncoding 12 F U)
    (he : E.shape=cardinalityTwelveNineTiedThreeNoCoreTriplesShape)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases small : ∃ A∈F, A.Nonempty ∧ A.card≤2
  · obtain ⟨A,hA,hAN,h2⟩ := small
    have pos := card_pos.mpr hAN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro D hD
      simpa using (mem_filter.mp hD).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin : ∀ A∈F, A.Nonempty → 3≤A.card := by
    intro A ha hn
    by_contra! h
    exact small ⟨A,ha,hn,by omega⟩
  have r : ShapeUnsat 12 E.shape [] := he.symm ▸ root
  exact cardinalityWeighted_shape_proof F U E hsub hu hmin r

#print axioms cardinalityWeighted_twelve_nine_tied_three

end UnionClosedBoundary.FiniteMask
