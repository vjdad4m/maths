import CardinalityCommonSunflowerMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def branch0Known : Finset ℕ := {3,12}
private def branch0Denied : Finset ℕ := ∅
private def branch0Allowed : Finset ℕ := range 64 \ branch0Denied
private def branch0Board : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,
  12,13,14,15,16,17,18,19,20,21,22,23,
  24,25,26,27,28,29,30,31,32,33,34,35,
  36,37,38,39,40,41,42,43,44,45,46,47,
  48,49,50,51,52,53,54,55,56,57,58,59,
  60,61,62,63,67,71,75,76,77,78,79,83,
  87,91,92,93,94,95,99,103,107,108,109,110,
  111,112,113,114,115,116,117,118,119,120,121,122,
  123,124,125,126,127}
private def branch0Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,79,3⟩,⟨0,115,3⟩,⟨0,124,1⟩,⟨1,77,1⟩,
  ⟨1,113,1⟩,⟨1,125,3⟩,⟨2,78,1⟩,⟨2,114,1⟩,
  ⟨2,126,3⟩,⟨3,15,1⟩,⟨3,127,2⟩,⟨4,71,1⟩,
  ⟨4,116,1⟩,⟨4,119,3⟩,⟨5,117,3⟩,⟨6,118,3⟩,
  ⟨7,119,1⟩,⟨8,75,1⟩,⟨8,120,1⟩,⟨8,123,3⟩,
  ⟨9,121,3⟩,⟨10,122,3⟩,⟨11,123,1⟩,⟨12,127,3⟩,
  ⟨13,125,1⟩,⟨14,126,1⟩,⟨16,83,1⟩,⟨16,92,1⟩,
  ⟨16,95,3⟩,⟨17,29,1⟩,⟨17,93,2⟩,⟨18,30,1⟩,
  ⟨18,94,2⟩,⟨19,31,1⟩,⟨20,23,1⟩,⟨20,87,2⟩,
  ⟨21,87,1⟩,⟨22,94,1⟩,⟨24,27,1⟩,⟨24,91,2⟩,
  ⟨25,91,1⟩,⟨26,95,1⟩,⟨28,31,1⟩,⟨32,99,1⟩,
  ⟨32,108,1⟩,⟨32,111,3⟩,⟨33,45,1⟩,⟨33,109,2⟩,
  ⟨34,46,1⟩,⟨34,110,2⟩,⟨35,47,1⟩,⟨36,39,1⟩,
  ⟨36,103,2⟩,⟨37,103,1⟩,⟨38,110,1⟩,⟨40,43,1⟩,
  ⟨40,107,2⟩,⟨41,107,1⟩,⟨42,111,1⟩,⟨44,47,1⟩,
  ⟨48,51,1⟩,⟨48,60,1⟩,⟨48,127,1⟩,⟨49,61,1⟩,
  ⟨50,62,1⟩,⟨52,55,1⟩,⟨56,59,1⟩,⟨67,127,1⟩,
  ⟨76,124,1⟩,⟨112,124,1⟩}
private theorem branch0Cover : maskUnionProduct branch0Allowed commonSunflowerMasks⊆branch0Board := by decide
private theorem branch0Rows :
    ∀ a∈branch0Board,signedImageDeficit (commonSunflowerOrdinaryScore a)≤outgoingCredit branch0Edges a := by decide
private theorem branch0Cols :
    ∀ a∈branch0Board,incomingCredit branch0Edges a≤max 0 (commonSunflowerOrdinaryScore a) := by decide
private theorem branch0Transitions :
    ∀ e∈branch0Edges,∀ x∈branch0Allowed,e.source∈commonSunflowerMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch0Known x) commonSunflowerMasks := by decide

private def branch1Known : Finset ℕ := {3}
private def branch1Denied : Finset ℕ := {12}
private def branch1Allowed : Finset ℕ := range 64 \ branch1Denied
private def branch1Board : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,
  13,14,15,16,17,18,19,20,21,22,23,24,
  25,26,27,28,29,30,31,32,33,34,35,36,
  37,38,39,40,41,42,43,44,45,46,47,48,
  49,50,51,52,53,54,55,56,57,58,59,60,
  61,62,63,67,71,75,76,77,78,79,83,87,
  91,92,93,94,95,99,103,107,108,109,110,111,
  112,113,114,115,116,117,118,119,120,121,122,123,
  124,125,126,127}
private def branch1Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,79,3⟩,⟨0,115,3⟩,⟨0,124,1⟩,⟨1,77,1⟩,
  ⟨1,113,1⟩,⟨1,125,3⟩,⟨2,78,1⟩,⟨2,114,1⟩,
  ⟨2,126,3⟩,⟨3,127,3⟩,⟨4,71,1⟩,⟨4,116,1⟩,
  ⟨4,119,3⟩,⟨5,117,3⟩,⟨6,118,3⟩,⟨7,119,1⟩,
  ⟨8,75,1⟩,⟨8,120,1⟩,⟨8,123,3⟩,⟨9,121,3⟩,
  ⟨10,122,3⟩,⟨11,123,1⟩,⟨13,15,1⟩,⟨14,126,1⟩,
  ⟨16,83,1⟩,⟨16,92,1⟩,⟨16,95,3⟩,⟨17,93,3⟩,
  ⟨18,94,3⟩,⟨19,95,1⟩,⟨20,23,1⟩,⟨20,87,2⟩,
  ⟨21,87,1⟩,⟨22,95,1⟩,⟨24,27,1⟩,⟨24,91,2⟩,
  ⟨25,91,1⟩,⟨26,123,1⟩,⟨28,31,1⟩,⟨32,99,1⟩,
  ⟨32,108,1⟩,⟨32,111,3⟩,⟨33,109,3⟩,⟨34,110,3⟩,
  ⟨35,111,1⟩,⟨36,39,1⟩,⟨36,103,2⟩,⟨37,103,1⟩,
  ⟨38,111,1⟩,⟨40,43,1⟩,⟨40,107,2⟩,⟨41,107,1⟩,
  ⟨42,126,1⟩,⟨44,47,1⟩,⟨48,51,1⟩,⟨48,124,2⟩,
  ⟨49,125,1⟩,⟨50,127,1⟩,⟨52,55,1⟩,⟨56,59,1⟩,
  ⟨67,127,1⟩,⟨76,127,1⟩,⟨112,127,1⟩}
private theorem branch1Cover : maskUnionProduct branch1Allowed commonSunflowerMasks⊆branch1Board := by decide
private theorem branch1Rows :
    ∀ a∈branch1Board,signedImageDeficit (commonSunflowerOrdinaryScore a)≤outgoingCredit branch1Edges a := by decide
private theorem branch1Cols :
    ∀ a∈branch1Board,incomingCredit branch1Edges a≤max 0 (commonSunflowerOrdinaryScore a) := by decide
private theorem branch1Transitions :
    ∀ e∈branch1Edges,∀ x∈branch1Allowed,e.source∈commonSunflowerMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch1Known x) commonSunflowerMasks := by decide

private def branch2Known : Finset ℕ := {1}
private def branch2Denied : Finset ℕ := {3}
private def branch2Allowed : Finset ℕ := range 64 \ branch2Denied
private def branch2Board : Finset ℕ := {0,1,2,4,5,6,7,8,9,10,11,12,
  13,14,15,16,17,18,19,20,21,22,23,24,
  25,26,27,28,29,30,31,32,33,34,35,36,
  37,38,39,40,41,42,43,44,45,46,47,48,
  49,50,51,52,53,54,55,56,57,58,59,60,
  61,62,63,67,71,75,76,77,78,79,83,87,
  91,92,93,94,95,99,103,107,108,109,110,111,
  112,113,114,115,116,117,118,119,120,121,122,123,
  124,125,126,127}
private def branch2Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,77,1⟩,⟨0,79,3⟩,⟨0,113,1⟩,⟨0,115,2⟩,
  ⟨1,115,1⟩,⟨1,125,4⟩,⟨2,78,1⟩,⟨2,114,1⟩,
  ⟨2,126,3⟩,⟨4,71,1⟩,⟨4,116,1⟩,⟨4,117,3⟩,
  ⟨5,119,3⟩,⟨6,118,3⟩,⟨7,119,1⟩,⟨8,75,1⟩,
  ⟨8,120,1⟩,⟨8,121,3⟩,⟨9,123,3⟩,⟨10,122,3⟩,
  ⟨11,123,1⟩,⟨12,124,3⟩,⟨13,127,1⟩,⟨14,15,1⟩,
  ⟨16,83,1⟩,⟨16,92,1⟩,⟨16,93,3⟩,⟨17,95,3⟩,
  ⟨18,94,3⟩,⟨19,95,1⟩,⟨20,87,3⟩,⟨21,95,1⟩,
  ⟨22,23,1⟩,⟨24,91,3⟩,⟨25,123,1⟩,⟨26,27,1⟩,
  ⟨28,29,1⟩,⟨32,99,1⟩,⟨32,108,1⟩,⟨32,109,3⟩,
  ⟨33,111,3⟩,⟨34,110,3⟩,⟨35,111,1⟩,⟨36,103,3⟩,
  ⟨37,119,1⟩,⟨38,39,1⟩,⟨40,107,3⟩,⟨41,111,1⟩,
  ⟨42,43,1⟩,⟨44,45,1⟩,⟨48,127,3⟩,⟨49,127,1⟩,
  ⟨50,51,1⟩,⟨52,53,1⟩,⟨56,57,1⟩,⟨67,127,1⟩,
  ⟨76,125,1⟩,⟨112,127,1⟩}
private theorem branch2Cover : maskUnionProduct branch2Allowed commonSunflowerMasks⊆branch2Board := by decide
private theorem branch2Rows :
    ∀ a∈branch2Board,signedImageDeficit (commonSunflowerOrdinaryScore a)≤outgoingCredit branch2Edges a := by decide
private theorem branch2Cols :
    ∀ a∈branch2Board,incomingCredit branch2Edges a≤max 0 (commonSunflowerOrdinaryScore a) := by decide
private theorem branch2Transitions :
    ∀ e∈branch2Edges,∀ x∈branch2Allowed,e.source∈commonSunflowerMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch2Known x) commonSunflowerMasks := by decide

private def branch3Known : Finset ℕ := {2}
private def branch3Denied : Finset ℕ := {3,1}
private def branch3Allowed : Finset ℕ := range 64 \ branch3Denied
private def branch3Board : Finset ℕ := {0,2,4,5,6,7,8,9,10,11,12,13,
  14,15,16,17,18,19,20,21,22,23,24,25,
  26,27,28,29,30,31,32,33,34,35,36,37,
  38,39,40,41,42,43,44,45,46,47,48,49,
  50,51,52,53,54,55,56,57,58,59,60,61,
  62,63,67,71,75,76,77,78,79,83,87,91,
  92,93,94,95,99,103,107,108,109,110,111,112,
  113,114,115,116,117,118,119,120,121,122,123,124,
  125,126,127}
private def branch3Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,78,1⟩,⟨0,79,3⟩,⟨0,114,1⟩,⟨0,115,2⟩,
  ⟨2,115,1⟩,⟨2,126,4⟩,⟨4,71,1⟩,⟨4,116,1⟩,
  ⟨4,118,3⟩,⟨5,77,1⟩,⟨5,117,2⟩,⟨6,119,3⟩,
  ⟨7,119,1⟩,⟨8,75,1⟩,⟨8,120,1⟩,⟨8,122,3⟩,
  ⟨9,121,3⟩,⟨10,123,3⟩,⟨11,123,1⟩,⟨12,124,3⟩,
  ⟨13,15,1⟩,⟨14,126,1⟩,⟨16,83,1⟩,⟨16,92,1⟩,
  ⟨16,94,3⟩,⟨17,93,3⟩,⟨18,95,3⟩,⟨19,95,1⟩,
  ⟨20,87,3⟩,⟨21,23,1⟩,⟨22,95,1⟩,⟨24,91,3⟩,
  ⟨25,27,1⟩,⟨26,123,1⟩,⟨28,30,1⟩,⟨32,99,1⟩,
  ⟨32,108,1⟩,⟨32,110,3⟩,⟨33,109,3⟩,⟨34,111,3⟩,
  ⟨35,111,1⟩,⟨36,103,3⟩,⟨37,39,1⟩,⟨38,119,1⟩,
  ⟨40,107,3⟩,⟨41,43,1⟩,⟨42,111,1⟩,⟨44,46,1⟩,
  ⟨48,127,3⟩,⟨49,51,1⟩,⟨50,127,1⟩,⟨52,54,1⟩,
  ⟨56,58,1⟩,⟨67,127,1⟩,⟨76,127,1⟩,⟨112,127,1⟩}
private theorem branch3Cover : maskUnionProduct branch3Allowed commonSunflowerMasks⊆branch3Board := by decide
private theorem branch3Rows :
    ∀ a∈branch3Board,signedImageDeficit (commonSunflowerOrdinaryScore a)≤outgoingCredit branch3Edges a := by decide
private theorem branch3Cols :
    ∀ a∈branch3Board,incomingCredit branch3Edges a≤max 0 (commonSunflowerOrdinaryScore a) := by decide
private theorem branch3Transitions :
    ∀ e∈branch3Edges,∀ x∈branch3Allowed,e.source∈commonSunflowerMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch3Known x) commonSunflowerMasks := by decide

private def branch4Known : Finset ℕ := ∅
private def branch4Denied : Finset ℕ := {3,1,2}
private def branch4Allowed : Finset ℕ := range 64 \ branch4Denied
private def branch4Board : Finset ℕ := {0,4,5,6,7,8,9,10,11,12,13,14,
  15,16,17,18,19,20,21,22,23,24,25,26,
  27,28,29,30,31,32,33,34,35,36,37,38,
  39,40,41,42,43,44,45,46,47,48,49,50,
  51,52,53,54,55,56,57,58,59,60,61,62,
  63,67,71,75,76,77,78,79,83,87,91,92,
  93,94,95,99,103,107,108,109,110,111,112,113,
  114,115,116,117,118,119,120,121,122,123,124,125,
  126,127}
private def branch4Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,79,3⟩,⟨0,115,3⟩,⟨0,124,1⟩,⟨4,71,1⟩,
  ⟨4,116,1⟩,⟨4,119,3⟩,⟨5,77,1⟩,⟨5,117,2⟩,
  ⟨6,78,1⟩,⟨6,118,2⟩,⟨7,119,1⟩,⟨8,75,1⟩,
  ⟨8,120,1⟩,⟨8,123,3⟩,⟨9,121,3⟩,⟨10,122,3⟩,
  ⟨11,123,1⟩,⟨12,124,2⟩,⟨12,127,1⟩,⟨13,125,1⟩,
  ⟨14,126,1⟩,⟨16,83,1⟩,⟨16,92,1⟩,⟨16,95,3⟩,
  ⟨17,93,3⟩,⟨18,94,3⟩,⟨19,95,1⟩,⟨20,87,3⟩,
  ⟨21,117,1⟩,⟨22,118,1⟩,⟨24,91,3⟩,⟨25,125,1⟩,
  ⟨26,126,1⟩,⟨28,95,1⟩,⟨32,99,1⟩,⟨32,108,1⟩,
  ⟨32,111,3⟩,⟨33,109,3⟩,⟨34,110,3⟩,⟨35,111,1⟩,
  ⟨36,103,3⟩,⟨37,125,1⟩,⟨38,126,1⟩,⟨40,107,3⟩,
  ⟨41,125,1⟩,⟨42,126,1⟩,⟨44,111,1⟩,⟨48,127,3⟩,
  ⟨49,113,1⟩,⟨50,114,1⟩,⟨52,119,1⟩,⟨56,123,1⟩,
  ⟨67,127,1⟩,⟨76,127,1⟩,⟨112,127,1⟩}
private theorem branch4Cover : maskUnionProduct branch4Allowed commonSunflowerMasks⊆branch4Board := by decide
private theorem branch4Rows :
    ∀ a∈branch4Board,signedImageDeficit (commonSunflowerOrdinaryScore a)≤outgoingCredit branch4Edges a := by decide
private theorem branch4Cols :
    ∀ a∈branch4Board,incomingCredit branch4Edges a≤max 0 (commonSunflowerOrdinaryScore a) := by decide
private theorem branch4Transitions :
    ∀ e∈branch4Edges,∀ x∈branch4Allowed,e.source∈commonSunflowerMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch4Known x) commonSunflowerMasks := by decide

theorem commonSunflower_ordinary_closed_masks (I : Finset ℕ) (rangeBound : I⊆range 64)
    (cl : ∀ a∈I,∀ b∈I,a|||b∈I) :
    0≤∑ a∈maskUnionProduct I commonSunflowerMasks,commonSunflowerOrdinaryScore a := by
  by_cases h0 : 3∈I
  · by_cases h1 : 12∈I
    · refine conditional_mask_transport I branch0Allowed branch0Known commonSunflowerMasks branch0Board
        commonSunflowerOrdinaryScore ?_ ?_ cl branch0Cover branch0Edges branch0Rows branch0Cols branch0Transitions
      · intro x xi
        refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
        simp [branch0Denied]
      · intro x xi
        simp only [branch0Known,mem_insert,mem_singleton] at xi
        rcases xi with rfl|rfl
        · exact h0
        · exact h1
    · refine conditional_mask_transport I branch1Allowed branch1Known commonSunflowerMasks branch1Board
        commonSunflowerOrdinaryScore ?_ ?_ cl branch1Cover branch1Edges branch1Rows branch1Cols branch1Transitions
      · intro x xi
        refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
        intro dx
        simp only [branch1Denied,mem_singleton] at dx
        subst x
        exact h1 xi
      · intro x xi
        simp only [branch1Known,mem_singleton] at xi
        subst x
        exact h0
  · by_cases h2 : 1∈I
    · refine conditional_mask_transport I branch2Allowed branch2Known commonSunflowerMasks branch2Board
        commonSunflowerOrdinaryScore ?_ ?_ cl branch2Cover branch2Edges branch2Rows branch2Cols branch2Transitions
      · intro x xi
        refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
        intro dx
        simp only [branch2Denied,mem_singleton] at dx
        subst x
        exact h0 xi
      · intro x xi
        simp only [branch2Known,mem_singleton] at xi
        subst x
        exact h2
    · by_cases h3 : 2∈I
      · refine conditional_mask_transport I branch3Allowed branch3Known commonSunflowerMasks branch3Board
          commonSunflowerOrdinaryScore ?_ ?_ cl branch3Cover branch3Edges branch3Rows branch3Cols branch3Transitions
        · intro x xi
          refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
          intro dx
          simp only [branch3Denied,mem_insert,mem_singleton] at dx
          rcases dx with rfl|rfl
          · exact h0 xi
          · exact h2 xi
        · intro x xi
          simp only [branch3Known,mem_singleton] at xi
          subst x
          exact h3
      · refine conditional_mask_transport I branch4Allowed branch4Known commonSunflowerMasks branch4Board
          commonSunflowerOrdinaryScore ?_ ?_ cl branch4Cover branch4Edges branch4Rows branch4Cols branch4Transitions
        · intro x xi
          refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
          intro dx
          simp only [branch4Denied,mem_insert,mem_singleton] at dx
          rcases dx with rfl|rfl|rfl
          · exact h0 xi
          · exact h2 xi
          · exact h3 xi
        · intro x xi
          simp only [branch4Known,notMem_empty] at xi

#print axioms commonSunflower_ordinary_closed_masks
end UnionClosedBoundary
