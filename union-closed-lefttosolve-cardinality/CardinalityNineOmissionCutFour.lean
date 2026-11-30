import CardinalityNineOmissionCutScores

namespace UnionClosedBoundary.NineMask
def cutShape0 : OmissionShape := [(1,0), (1,0), (1,6)]
theorem cutShape0_check : shapeCutPass cutShape0 2 (shapeHigh cutShape0) := by decide +kernel

def cutShape1 : OmissionShape := [(1,0), (1,7)]
theorem cutShape1_check : shapeCutPass cutShape1 1 (shapeHigh cutShape1) := by decide +kernel

def cutShape2 : OmissionShape := [(1,1), (1,6)]
theorem cutShape2_check : shapeCutPass cutShape2 1 (shapeHigh cutShape2) := by decide +kernel

def cutShape3 : OmissionShape := [(1,2), (1,5)]
theorem cutShape3_check : shapeCutPass cutShape3 1 (shapeHigh cutShape3) := by decide +kernel

def cutShapes : List OmissionShape := [cutShape0, cutShape1, cutShape2, cutShape3]
theorem cutShape_witness (s : OmissionShape) (h : s ∈ cutShapes) :
    ∃ k, shapeCutPass s k (shapeHigh s) := by
  simp only [cutShapes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨_,cutShape0_check⟩
  · exact ⟨_,cutShape1_check⟩
  · exact ⟨_,cutShape2_check⟩
  · exact ⟨_,cutShape3_check⟩
end UnionClosedBoundary.NineMask
