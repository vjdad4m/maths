import CardinalityTenStrongResumeLeaf17Inputs
import CardinalityTenStrongResumeLeaf17Part0
import CardinalityTenStrongResumeLeaf17Part1
import CardinalityTenStrongResumeLeaf17Part2
import CardinalityTenStrongResumeLeaf17Part3
import CardinalityTenStrongResumeLeaf17Part4
import CardinalityTenStrongResumeLeaf17Part5
import CardinalityTenStrongResumeLeaf17Part6
import CardinalityTenStrongResumeLeaf17Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem strongResumeChunks17_all : ∀ j : Fin 64, strongFastCachedChunk strongResumeMask strongResumeCombo17 j.val = strongResumeChunks17[j.val]! := by
  intro j
  fin_cases j
  · exact strongResumeChunks17_0
  · exact strongResumeChunks17_1
  · exact strongResumeChunks17_2
  · exact strongResumeChunks17_3
  · exact strongResumeChunks17_4
  · exact strongResumeChunks17_5
  · exact strongResumeChunks17_6
  · exact strongResumeChunks17_7
  · exact strongResumeChunks17_8
  · exact strongResumeChunks17_9
  · exact strongResumeChunks17_10
  · exact strongResumeChunks17_11
  · exact strongResumeChunks17_12
  · exact strongResumeChunks17_13
  · exact strongResumeChunks17_14
  · exact strongResumeChunks17_15
  · exact strongResumeChunks17_16
  · exact strongResumeChunks17_17
  · exact strongResumeChunks17_18
  · exact strongResumeChunks17_19
  · exact strongResumeChunks17_20
  · exact strongResumeChunks17_21
  · exact strongResumeChunks17_22
  · exact strongResumeChunks17_23
  · exact strongResumeChunks17_24
  · exact strongResumeChunks17_25
  · exact strongResumeChunks17_26
  · exact strongResumeChunks17_27
  · exact strongResumeChunks17_28
  · exact strongResumeChunks17_29
  · exact strongResumeChunks17_30
  · exact strongResumeChunks17_31
  · exact strongResumeChunks17_32
  · exact strongResumeChunks17_33
  · exact strongResumeChunks17_34
  · exact strongResumeChunks17_35
  · exact strongResumeChunks17_36
  · exact strongResumeChunks17_37
  · exact strongResumeChunks17_38
  · exact strongResumeChunks17_39
  · exact strongResumeChunks17_40
  · exact strongResumeChunks17_41
  · exact strongResumeChunks17_42
  · exact strongResumeChunks17_43
  · exact strongResumeChunks17_44
  · exact strongResumeChunks17_45
  · exact strongResumeChunks17_46
  · exact strongResumeChunks17_47
  · exact strongResumeChunks17_48
  · exact strongResumeChunks17_49
  · exact strongResumeChunks17_50
  · exact strongResumeChunks17_51
  · exact strongResumeChunks17_52
  · exact strongResumeChunks17_53
  · exact strongResumeChunks17_54
  · exact strongResumeChunks17_55
  · exact strongResumeChunks17_56
  · exact strongResumeChunks17_57
  · exact strongResumeChunks17_58
  · exact strongResumeChunks17_59
  · exact strongResumeChunks17_60
  · exact strongResumeChunks17_61
  · exact strongResumeChunks17_62
  · exact strongResumeChunks17_63
def strongResumeLeaf17 : StrongShapeUnsat 10 strongResumeShape strongResumeFixed17 := .leaf strongResumeCombo17
  (strongPass_from_fast_cached_chunks strongResumeShape (shapeKnown 10 strongResumeShape) strongResumeFixed17 strongResumeCombo17
    strongResumeMask strongResumeMask_checked (fun j => strongResumeChunks17[j]!) (by decide +kernel) strongResumeChunks17_all (by decide +kernel))

#print axioms strongResumeLeaf17
end UnionClosedBoundary.FiniteMask
