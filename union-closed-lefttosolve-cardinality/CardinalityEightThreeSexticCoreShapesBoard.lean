import CardinalityEightThreeSexticCheckedTwo0
import CardinalityEightThreeSexticCheckedTwo1
import CardinalityEightThreeSexticCheckedTwo2
import CardinalityEightThreeSexticCheckedTwo3
import CardinalityEightThreeSexticCheckedTwo4
import CardinalityEightThreeSexticCheckedThree0
import CardinalityEightThreeSexticCheckedThree1
import CardinalityEightThreeSexticCheckedThree2
import CardinalityEightThreeSexticCheckedThree3
import CardinalityEightThreeSexticCheckedThree4
import CardinalityEightThreeSexticCheckedOuter0
import CardinalityEightThreeSexticCheckedOuter1
import CardinalityEightThreeSexticCheckedOuter2
import CardinalityEightThreeSexticCheckedOuter3
import CardinalityEightThreeSexticCheckedOuter4

namespace UnionClosedBoundary.ThreeSexticNormalize

theorem normalizedOuter (S : Finset ℕ) (h : shape S) : outerProfile S := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact checkedOuter0
  · exact checkedOuter1
  · exact checkedOuter2
  · exact checkedOuter3
  · exact checkedOuter4

theorem normalizedTwo (S : Finset ℕ) (h : shape S) : ∀ r ∈ covered S 3, twoProfile S r := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact checkedTwo0
  · exact checkedTwo1
  · exact checkedTwo2
  · exact checkedTwo3
  · exact checkedTwo4

theorem normalizedThree (S : Finset ℕ) (h : shape S) : ∀ r ∈ covered S 3, threeProfile S r := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact checkedThree0
  · exact checkedThree1
  · exact checkedThree2
  · exact checkedThree3
  · exact checkedThree4

#print axioms normalizedOuter
#print axioms normalizedTwo
#print axioms normalizedThree
end UnionClosedBoundary.ThreeSexticNormalize
