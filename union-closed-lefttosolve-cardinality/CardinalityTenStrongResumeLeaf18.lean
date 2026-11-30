import CardinalityTenStrongResumeLeaf18Inputs
import CardinalityTenStrongResumeLeaf18Part0
import CardinalityTenStrongResumeLeaf18Part1
import CardinalityTenStrongResumeLeaf18Part2
import CardinalityTenStrongResumeLeaf18Part3
import CardinalityTenStrongResumeLeaf18Part4
import CardinalityTenStrongResumeLeaf18Part5
import CardinalityTenStrongResumeLeaf18Part6
import CardinalityTenStrongResumeLeaf18Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem strongResumeChunks18_all : ∀ j : Fin 64, strongFastCachedChunk strongResumeMask strongResumeCombo18 j.val = strongResumeChunks18[j.val]! := by
  intro j
  fin_cases j
  · exact strongResumeChunks18_0
  · exact strongResumeChunks18_1
  · exact strongResumeChunks18_2
  · exact strongResumeChunks18_3
  · exact strongResumeChunks18_4
  · exact strongResumeChunks18_5
  · exact strongResumeChunks18_6
  · exact strongResumeChunks18_7
  · exact strongResumeChunks18_8
  · exact strongResumeChunks18_9
  · exact strongResumeChunks18_10
  · exact strongResumeChunks18_11
  · exact strongResumeChunks18_12
  · exact strongResumeChunks18_13
  · exact strongResumeChunks18_14
  · exact strongResumeChunks18_15
  · exact strongResumeChunks18_16
  · exact strongResumeChunks18_17
  · exact strongResumeChunks18_18
  · exact strongResumeChunks18_19
  · exact strongResumeChunks18_20
  · exact strongResumeChunks18_21
  · exact strongResumeChunks18_22
  · exact strongResumeChunks18_23
  · exact strongResumeChunks18_24
  · exact strongResumeChunks18_25
  · exact strongResumeChunks18_26
  · exact strongResumeChunks18_27
  · exact strongResumeChunks18_28
  · exact strongResumeChunks18_29
  · exact strongResumeChunks18_30
  · exact strongResumeChunks18_31
  · exact strongResumeChunks18_32
  · exact strongResumeChunks18_33
  · exact strongResumeChunks18_34
  · exact strongResumeChunks18_35
  · exact strongResumeChunks18_36
  · exact strongResumeChunks18_37
  · exact strongResumeChunks18_38
  · exact strongResumeChunks18_39
  · exact strongResumeChunks18_40
  · exact strongResumeChunks18_41
  · exact strongResumeChunks18_42
  · exact strongResumeChunks18_43
  · exact strongResumeChunks18_44
  · exact strongResumeChunks18_45
  · exact strongResumeChunks18_46
  · exact strongResumeChunks18_47
  · exact strongResumeChunks18_48
  · exact strongResumeChunks18_49
  · exact strongResumeChunks18_50
  · exact strongResumeChunks18_51
  · exact strongResumeChunks18_52
  · exact strongResumeChunks18_53
  · exact strongResumeChunks18_54
  · exact strongResumeChunks18_55
  · exact strongResumeChunks18_56
  · exact strongResumeChunks18_57
  · exact strongResumeChunks18_58
  · exact strongResumeChunks18_59
  · exact strongResumeChunks18_60
  · exact strongResumeChunks18_61
  · exact strongResumeChunks18_62
  · exact strongResumeChunks18_63
def strongResumeLeaf18 : StrongShapeUnsat 10 strongResumeShape strongResumeFixed18 := .leaf strongResumeCombo18
  (strongPass_from_fast_cached_chunks strongResumeShape (shapeKnown 10 strongResumeShape) strongResumeFixed18 strongResumeCombo18
    strongResumeMask strongResumeMask_checked (fun j => strongResumeChunks18[j]!) (by decide +kernel) strongResumeChunks18_all (by decide +kernel))

#print axioms strongResumeLeaf18
end UnionClosedBoundary.FiniteMask
