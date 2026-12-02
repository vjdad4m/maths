import TenPortBoardModels

namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem listed_iso3 (w : ℕ) (inc : Included 3 w) :
    ∃ r : Model, Nonempty (board 3 w ≃g rep r) := by
  change w ∈ [127993350,128976010,216073482,190907658,127993098,112235018,82971658,61903882,82876426,57710602,61998610,32640018,82874914,32543778,61900354,216073356,190907532,127992972,126027020,207718924,157387788,94473228,81988620,81893388,61015572,157387284,31656980,31561748,81891876,127992216,61998232,61903000,61015320,94472472,78841368,53675544,53643800,45257240,28478488,78698520,53532696,57803944,57708712,207717160,56821032,53642792,41062952,24284200,53531688,112231112,81889608,45254216,41060936,15895624,45143112,32638128,32542896,157385520,94470960,31655216,28476976,24283696,15897136,28365872,61899472,31557968,82871008,57705184,81888096,78693984,53528160] at inc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
  rcases inc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨11,verifiedIso _ _ _ ![2,3,0,1,6,7,4,5,9,8] (by decide) (by decide)⟩
  · exact ⟨12,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨13,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨14,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨15,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨15,verifiedIso _ _ _ ![2,3,0,1,5,6,7,4,9,8] (by decide) (by decide)⟩
  · exact ⟨16,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨17,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨17,verifiedIso _ _ _ ![0,1,2,3,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨18,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨19,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨16,verifiedIso _ _ _ ![2,3,0,1,6,4,5,7,9,8] (by decide) (by decide)⟩
  · exact ⟨20,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨21,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨13,verifiedIso _ _ _ ![0,1,3,2,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨12,verifiedIso _ _ _ ![0,1,3,2,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨14,verifiedIso _ _ _ ![0,1,3,2,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨11,verifiedIso _ _ _ ![2,3,1,0,6,7,4,5,9,8] (by decide) (by decide)⟩
  · exact ⟨15,verifiedIso _ _ _ ![0,1,3,2,4,6,7,5,8,9] (by decide) (by decide)⟩
  · exact ⟨17,verifiedIso _ _ _ ![0,1,3,2,4,6,7,5,8,9] (by decide) (by decide)⟩
  · exact ⟨17,verifiedIso _ _ _ ![0,1,3,2,4,7,6,5,8,9] (by decide) (by decide)⟩
  · exact ⟨15,verifiedIso _ _ _ ![2,3,1,0,5,6,7,4,9,8] (by decide) (by decide)⟩
  · exact ⟨16,verifiedIso _ _ _ ![0,1,3,2,4,6,7,5,8,9] (by decide) (by decide)⟩
  · exact ⟨18,verifiedIso _ _ _ ![0,1,3,2,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨16,verifiedIso _ _ _ ![2,3,1,0,6,5,7,4,9,8] (by decide) (by decide)⟩
  · exact ⟨19,verifiedIso _ _ _ ![0,1,3,2,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨20,verifiedIso _ _ _ ![0,1,3,2,4,6,7,5,8,9] (by decide) (by decide)⟩
  · exact ⟨21,verifiedIso _ _ _ ![0,1,3,2,4,6,7,5,8,9] (by decide) (by decide)⟩
  · exact ⟨11,verifiedIso _ _ _ ![1,0,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨18,verifiedIso _ _ _ ![1,0,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨21,verifiedIso _ _ _ ![1,0,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨18,verifiedIso _ _ _ ![1,0,3,2,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨16,verifiedIso _ _ _ ![3,2,1,0,6,7,5,4,9,8] (by decide) (by decide)⟩
  · exact ⟨22,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨22,verifiedIso _ _ _ ![0,1,2,3,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨23,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨24,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨24,verifiedIso _ _ _ ![3,2,1,0,6,7,5,4,9,8] (by decide) (by decide)⟩
  · exact ⟨25,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨25,verifiedIso _ _ _ ![0,1,2,3,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨15,verifiedIso _ _ _ ![3,2,0,1,6,5,7,4,9,8] (by decide) (by decide)⟩
  · exact ⟨16,verifiedIso _ _ _ ![3,2,0,1,6,4,7,5,9,8] (by decide) (by decide)⟩
  · exact ⟨15,verifiedIso _ _ _ ![1,0,3,2,4,6,7,5,8,9] (by decide) (by decide)⟩
  · exact ⟨15,verifiedIso _ _ _ ![3,2,1,0,6,5,7,4,9,8] (by decide) (by decide)⟩
  · exact ⟨23,verifiedIso _ _ _ ![0,1,3,2,4,6,5,7,8,9] (by decide) (by decide)⟩
  · exact ⟨24,verifiedIso _ _ _ ![0,1,3,2,4,6,5,7,8,9] (by decide) (by decide)⟩
  · exact ⟨24,verifiedIso _ _ _ ![3,2,0,1,6,5,7,4,9,8] (by decide) (by decide)⟩
  · exact ⟨26,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨15,verifiedIso _ _ _ ![1,0,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨21,verifiedIso _ _ _ ![1,0,3,2,4,6,7,5,8,9] (by decide) (by decide)⟩
  · exact ⟨24,verifiedIso _ _ _ ![1,0,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨24,verifiedIso _ _ _ ![1,0,3,2,4,6,5,7,8,9] (by decide) (by decide)⟩
  · exact ⟨27,verifiedIso _ _ _ ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨27,verifiedIso _ _ _ ![2,3,1,0,5,6,4,7,9,8] (by decide) (by decide)⟩
  · exact ⟨19,verifiedIso _ _ _ ![1,0,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨20,verifiedIso _ _ _ ![1,0,2,3,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨17,verifiedIso _ _ _ ![1,0,3,2,4,6,7,5,8,9] (by decide) (by decide)⟩
  · exact ⟨17,verifiedIso _ _ _ ![1,0,3,2,4,7,6,5,8,9] (by decide) (by decide)⟩
  · exact ⟨19,verifiedIso _ _ _ ![1,0,3,2,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨24,verifiedIso _ _ _ ![2,3,1,0,6,7,5,4,9,8] (by decide) (by decide)⟩
  · exact ⟨24,verifiedIso _ _ _ ![2,3,0,1,6,5,7,4,9,8] (by decide) (by decide)⟩
  · exact ⟨27,verifiedIso _ _ _ ![1,0,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨27,verifiedIso _ _ _ ![2,3,0,1,4,7,5,6,9,8] (by decide) (by decide)⟩
  · exact ⟨16,verifiedIso _ _ _ ![1,0,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨20,verifiedIso _ _ _ ![1,0,3,2,4,7,6,5,8,9] (by decide) (by decide)⟩
  · exact ⟨17,verifiedIso _ _ _ ![1,0,2,3,4,5,6,7,8,9] (by decide) (by decide)⟩
  · exact ⟨17,verifiedIso _ _ _ ![1,0,2,3,4,5,7,6,8,9] (by decide) (by decide)⟩
  · exact ⟨16,verifiedIso _ _ _ ![1,0,3,2,4,6,7,5,8,9] (by decide) (by decide)⟩
  · exact ⟨25,verifiedIso _ _ _ ![0,1,3,2,6,7,4,5,8,9] (by decide) (by decide)⟩
  · exact ⟨25,verifiedIso _ _ _ ![0,1,3,2,7,6,4,5,8,9] (by decide) (by decide)⟩

#print axioms listed_iso3
end CubicAttachment.TenTwoExit
