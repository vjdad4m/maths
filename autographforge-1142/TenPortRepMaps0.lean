import TenPortBoardModels

namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem listed_iso0 (w : ℕ) (inc : Included 0 w) :
    ∃ r : Model, Nonempty (board 0 w ≃g rep r) := by
  change w ∈ [57241633,81424417,82161697,56012833,85839905,45010977,78706712,53540888,53049368,77232152,77969432,51820568,76494872,51329048,70637592,20568088,37148696,12245016,69163032,36657176,18847768,11507736,14317648,15054928,18733136] at inc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
  rcases inc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨0,verifiedIso _ _ _ ![0,1,3,2,5,4,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨0,verifiedIso _ _ _ ![0,1,2,3,5,4,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨0,verifiedIso _ _ _ ![0,1,3,2,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨0,verifiedIso _ _ _ ![0,1,2,5,3,4,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨0,verifiedIso _ _ _ ![0,1,3,4,2,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨1,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨1,verifiedIso _ _ _ ![0,1,2,3,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨2,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨2,verifiedIso _ _ _ ![0,1,2,3,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨2,verifiedIso _ _ _ ![0,1,3,2,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨2,verifiedIso _ _ _ ![0,1,3,2,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨1,verifiedIso _ _ _ ![0,1,3,2,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨1,verifiedIso _ _ _ ![0,1,3,2,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨3,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨3,verifiedIso _ _ _ ![0,1,2,3,5,4,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨3,verifiedIso _ _ _ ![0,1,2,3,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨3,verifiedIso _ _ _ ![0,1,2,3,5,4,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨3,verifiedIso _ _ _ ![0,1,3,2,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨3,verifiedIso _ _ _ ![0,1,3,2,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨3,verifiedIso _ _ _ ![0,1,3,2,5,4,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨3,verifiedIso _ _ _ ![0,1,3,2,5,4,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨4,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨4,verifiedIso _ _ _ ![0,1,3,2,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨4,verifiedIso _ _ _ ![0,1,3,4,2,5,6,7,8,9] (by decide) (by decide)⟩

#print axioms listed_iso0
end CubicAttachment.TenTwoExit
