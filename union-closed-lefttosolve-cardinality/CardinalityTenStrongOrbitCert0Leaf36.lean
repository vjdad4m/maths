import CardinalityTenStrongOrbitCert0Leaf36Inputs
import CardinalityTenStrongOrbitCert0Leaf36Part0
import CardinalityTenStrongOrbitCert0Leaf36Part1
import CardinalityTenStrongOrbitCert0Leaf36Part2
import CardinalityTenStrongOrbitCert0Leaf36Part3
import CardinalityTenStrongOrbitCert0Leaf36Part4
import CardinalityTenStrongOrbitCert0Leaf36Part5
import CardinalityTenStrongOrbitCert0Leaf36Part6
import CardinalityTenStrongOrbitCert0Leaf36Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_36 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_36 j.val = lpChunkClaims0_36[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_36_0
  · exact lpChunks0_36_1
  · exact lpChunks0_36_2
  · exact lpChunks0_36_3
  · exact lpChunks0_36_4
  · exact lpChunks0_36_5
  · exact lpChunks0_36_6
  · exact lpChunks0_36_7
  · exact lpChunks0_36_8
  · exact lpChunks0_36_9
  · exact lpChunks0_36_10
  · exact lpChunks0_36_11
  · exact lpChunks0_36_12
  · exact lpChunks0_36_13
  · exact lpChunks0_36_14
  · exact lpChunks0_36_15
  · exact lpChunks0_36_16
  · exact lpChunks0_36_17
  · exact lpChunks0_36_18
  · exact lpChunks0_36_19
  · exact lpChunks0_36_20
  · exact lpChunks0_36_21
  · exact lpChunks0_36_22
  · exact lpChunks0_36_23
  · exact lpChunks0_36_24
  · exact lpChunks0_36_25
  · exact lpChunks0_36_26
  · exact lpChunks0_36_27
  · exact lpChunks0_36_28
  · exact lpChunks0_36_29
  · exact lpChunks0_36_30
  · exact lpChunks0_36_31
  · exact lpChunks0_36_32
  · exact lpChunks0_36_33
  · exact lpChunks0_36_34
  · exact lpChunks0_36_35
  · exact lpChunks0_36_36
  · exact lpChunks0_36_37
  · exact lpChunks0_36_38
  · exact lpChunks0_36_39
  · exact lpChunks0_36_40
  · exact lpChunks0_36_41
  · exact lpChunks0_36_42
  · exact lpChunks0_36_43
  · exact lpChunks0_36_44
  · exact lpChunks0_36_45
  · exact lpChunks0_36_46
  · exact lpChunks0_36_47
  · exact lpChunks0_36_48
  · exact lpChunks0_36_49
  · exact lpChunks0_36_50
  · exact lpChunks0_36_51
  · exact lpChunks0_36_52
  · exact lpChunks0_36_53
  · exact lpChunks0_36_54
  · exact lpChunks0_36_55
  · exact lpChunks0_36_56
  · exact lpChunks0_36_57
  · exact lpChunks0_36_58
  · exact lpChunks0_36_59
  · exact lpChunks0_36_60
  · exact lpChunks0_36_61
  · exact lpChunks0_36_62
  · exact lpChunks0_36_63
def lpNodes0_36 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_36 := .leaf lpCombos0_36
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_36 lpCombos0_36 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_36[j]!)
    (by decide +kernel) lpAlls0_36 (by decide +kernel))

#print axioms lpNodes0_36

end UnionClosedBoundary.FiniteMask
