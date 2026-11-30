import CardinalityTenStrongOrbitCert0Leaf29Inputs
import CardinalityTenStrongOrbitCert0Leaf29Part0
import CardinalityTenStrongOrbitCert0Leaf29Part1
import CardinalityTenStrongOrbitCert0Leaf29Part2
import CardinalityTenStrongOrbitCert0Leaf29Part3
import CardinalityTenStrongOrbitCert0Leaf29Part4
import CardinalityTenStrongOrbitCert0Leaf29Part5
import CardinalityTenStrongOrbitCert0Leaf29Part6
import CardinalityTenStrongOrbitCert0Leaf29Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_29 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_29 j.val = lpChunkClaims0_29[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_29_0
  · exact lpChunks0_29_1
  · exact lpChunks0_29_2
  · exact lpChunks0_29_3
  · exact lpChunks0_29_4
  · exact lpChunks0_29_5
  · exact lpChunks0_29_6
  · exact lpChunks0_29_7
  · exact lpChunks0_29_8
  · exact lpChunks0_29_9
  · exact lpChunks0_29_10
  · exact lpChunks0_29_11
  · exact lpChunks0_29_12
  · exact lpChunks0_29_13
  · exact lpChunks0_29_14
  · exact lpChunks0_29_15
  · exact lpChunks0_29_16
  · exact lpChunks0_29_17
  · exact lpChunks0_29_18
  · exact lpChunks0_29_19
  · exact lpChunks0_29_20
  · exact lpChunks0_29_21
  · exact lpChunks0_29_22
  · exact lpChunks0_29_23
  · exact lpChunks0_29_24
  · exact lpChunks0_29_25
  · exact lpChunks0_29_26
  · exact lpChunks0_29_27
  · exact lpChunks0_29_28
  · exact lpChunks0_29_29
  · exact lpChunks0_29_30
  · exact lpChunks0_29_31
  · exact lpChunks0_29_32
  · exact lpChunks0_29_33
  · exact lpChunks0_29_34
  · exact lpChunks0_29_35
  · exact lpChunks0_29_36
  · exact lpChunks0_29_37
  · exact lpChunks0_29_38
  · exact lpChunks0_29_39
  · exact lpChunks0_29_40
  · exact lpChunks0_29_41
  · exact lpChunks0_29_42
  · exact lpChunks0_29_43
  · exact lpChunks0_29_44
  · exact lpChunks0_29_45
  · exact lpChunks0_29_46
  · exact lpChunks0_29_47
  · exact lpChunks0_29_48
  · exact lpChunks0_29_49
  · exact lpChunks0_29_50
  · exact lpChunks0_29_51
  · exact lpChunks0_29_52
  · exact lpChunks0_29_53
  · exact lpChunks0_29_54
  · exact lpChunks0_29_55
  · exact lpChunks0_29_56
  · exact lpChunks0_29_57
  · exact lpChunks0_29_58
  · exact lpChunks0_29_59
  · exact lpChunks0_29_60
  · exact lpChunks0_29_61
  · exact lpChunks0_29_62
  · exact lpChunks0_29_63
def lpNodes0_29 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_29 := .leaf lpCombos0_29
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_29 lpCombos0_29 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_29[j]!)
    (by decide +kernel) lpAlls0_29 (by decide +kernel))

#print axioms lpNodes0_29

end UnionClosedBoundary.FiniteMask
