import CardinalityTenStrongResumeLeaf16Inputs
import CardinalityTenStrongResumeLeaf16Part0
import CardinalityTenStrongResumeLeaf16Part1
import CardinalityTenStrongResumeLeaf16Part2
import CardinalityTenStrongResumeLeaf16Part3
import CardinalityTenStrongResumeLeaf16Part4
import CardinalityTenStrongResumeLeaf16Part5
import CardinalityTenStrongResumeLeaf16Part6
import CardinalityTenStrongResumeLeaf16Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem strongResumeChunks16_all : ∀ j : Fin 64, strongFastCachedChunk strongResumeMask strongResumeCombo16 j.val = strongResumeChunks16[j.val]! := by
  intro j
  fin_cases j
  · exact strongResumeChunks16_0
  · exact strongResumeChunks16_1
  · exact strongResumeChunks16_2
  · exact strongResumeChunks16_3
  · exact strongResumeChunks16_4
  · exact strongResumeChunks16_5
  · exact strongResumeChunks16_6
  · exact strongResumeChunks16_7
  · exact strongResumeChunks16_8
  · exact strongResumeChunks16_9
  · exact strongResumeChunks16_10
  · exact strongResumeChunks16_11
  · exact strongResumeChunks16_12
  · exact strongResumeChunks16_13
  · exact strongResumeChunks16_14
  · exact strongResumeChunks16_15
  · exact strongResumeChunks16_16
  · exact strongResumeChunks16_17
  · exact strongResumeChunks16_18
  · exact strongResumeChunks16_19
  · exact strongResumeChunks16_20
  · exact strongResumeChunks16_21
  · exact strongResumeChunks16_22
  · exact strongResumeChunks16_23
  · exact strongResumeChunks16_24
  · exact strongResumeChunks16_25
  · exact strongResumeChunks16_26
  · exact strongResumeChunks16_27
  · exact strongResumeChunks16_28
  · exact strongResumeChunks16_29
  · exact strongResumeChunks16_30
  · exact strongResumeChunks16_31
  · exact strongResumeChunks16_32
  · exact strongResumeChunks16_33
  · exact strongResumeChunks16_34
  · exact strongResumeChunks16_35
  · exact strongResumeChunks16_36
  · exact strongResumeChunks16_37
  · exact strongResumeChunks16_38
  · exact strongResumeChunks16_39
  · exact strongResumeChunks16_40
  · exact strongResumeChunks16_41
  · exact strongResumeChunks16_42
  · exact strongResumeChunks16_43
  · exact strongResumeChunks16_44
  · exact strongResumeChunks16_45
  · exact strongResumeChunks16_46
  · exact strongResumeChunks16_47
  · exact strongResumeChunks16_48
  · exact strongResumeChunks16_49
  · exact strongResumeChunks16_50
  · exact strongResumeChunks16_51
  · exact strongResumeChunks16_52
  · exact strongResumeChunks16_53
  · exact strongResumeChunks16_54
  · exact strongResumeChunks16_55
  · exact strongResumeChunks16_56
  · exact strongResumeChunks16_57
  · exact strongResumeChunks16_58
  · exact strongResumeChunks16_59
  · exact strongResumeChunks16_60
  · exact strongResumeChunks16_61
  · exact strongResumeChunks16_62
  · exact strongResumeChunks16_63
def strongResumeLeaf16 : StrongShapeUnsat 10 strongResumeShape strongResumeFixed16 := .leaf strongResumeCombo16
  (strongPass_from_fast_cached_chunks strongResumeShape (shapeKnown 10 strongResumeShape) strongResumeFixed16 strongResumeCombo16
    strongResumeMask strongResumeMask_checked (fun j => strongResumeChunks16[j]!) (by decide +kernel) strongResumeChunks16_all (by decide +kernel))

#print axioms strongResumeLeaf16
end UnionClosedBoundary.FiniteMask
