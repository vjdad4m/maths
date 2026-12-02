import TenPortBoardModels

namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem listed_iso2 (w : ℕ) (inc : Included 2 w) :
    ∃ r : Model, Nonempty (board 2 w ≃g rep r) := by
  change w ∈ [118949380,111609348,94045700,61539844,45028360,41358344,16454664,33163408,29034000,45024832] at inc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
  rcases inc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨6,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨6,verifiedIso _ _ _ ![0,1,2,3,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨6,verifiedIso _ _ _ ![0,1,2,3,5,4,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨6,verifiedIso _ _ _ ![0,1,2,3,5,4,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨7,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨7,verifiedIso _ _ _ ![0,2,1,3,4,6,5,7,9,8] (by decide) (by decide)⟩
  · exact ⟨8,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨9,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨10,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨10,verifiedIso _ _ _ ![0,2,1,3,6,7,4,5,9,8] (by decide) (by decide)⟩

#print axioms listed_iso2
end CubicAttachment.TenTwoExit
