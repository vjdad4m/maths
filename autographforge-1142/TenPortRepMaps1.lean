import TenPortBoardModels

namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem listed_iso1 (w : ℕ) (inc : Included 1 w) :
    ∃ r : Model, Nonempty (board 1 w ≃g rep r) := by
  change w ∈ [57241632,81424416,82161696,56012832,85839904,45010976] at inc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
  rcases inc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨5,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨5,verifiedIso _ _ _ ![0,1,3,2,5,4,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨5,verifiedIso _ _ _ ![0,1,2,3,5,4,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨5,verifiedIso _ _ _ ![0,1,3,2,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨5,verifiedIso _ _ _ ![0,1,2,5,3,4,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨5,verifiedIso _ _ _ ![0,1,3,4,2,5,6,7,8,9] (by decide) (by decide)⟩

#print axioms listed_iso1
end CubicAttachment.TenTwoExit
