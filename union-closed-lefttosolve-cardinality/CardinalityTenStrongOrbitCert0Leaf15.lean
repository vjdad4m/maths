import CardinalityTenStrongOrbitCert0Leaf15Inputs
import CardinalityTenStrongOrbitCert0Leaf15Part0
import CardinalityTenStrongOrbitCert0Leaf15Part1
import CardinalityTenStrongOrbitCert0Leaf15Part2
import CardinalityTenStrongOrbitCert0Leaf15Part3
import CardinalityTenStrongOrbitCert0Leaf15Part4
import CardinalityTenStrongOrbitCert0Leaf15Part5
import CardinalityTenStrongOrbitCert0Leaf15Part6
import CardinalityTenStrongOrbitCert0Leaf15Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_15 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_15 j.val = lpChunkClaims0_15[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_15_0
  · exact lpChunks0_15_1
  · exact lpChunks0_15_2
  · exact lpChunks0_15_3
  · exact lpChunks0_15_4
  · exact lpChunks0_15_5
  · exact lpChunks0_15_6
  · exact lpChunks0_15_7
  · exact lpChunks0_15_8
  · exact lpChunks0_15_9
  · exact lpChunks0_15_10
  · exact lpChunks0_15_11
  · exact lpChunks0_15_12
  · exact lpChunks0_15_13
  · exact lpChunks0_15_14
  · exact lpChunks0_15_15
  · exact lpChunks0_15_16
  · exact lpChunks0_15_17
  · exact lpChunks0_15_18
  · exact lpChunks0_15_19
  · exact lpChunks0_15_20
  · exact lpChunks0_15_21
  · exact lpChunks0_15_22
  · exact lpChunks0_15_23
  · exact lpChunks0_15_24
  · exact lpChunks0_15_25
  · exact lpChunks0_15_26
  · exact lpChunks0_15_27
  · exact lpChunks0_15_28
  · exact lpChunks0_15_29
  · exact lpChunks0_15_30
  · exact lpChunks0_15_31
  · exact lpChunks0_15_32
  · exact lpChunks0_15_33
  · exact lpChunks0_15_34
  · exact lpChunks0_15_35
  · exact lpChunks0_15_36
  · exact lpChunks0_15_37
  · exact lpChunks0_15_38
  · exact lpChunks0_15_39
  · exact lpChunks0_15_40
  · exact lpChunks0_15_41
  · exact lpChunks0_15_42
  · exact lpChunks0_15_43
  · exact lpChunks0_15_44
  · exact lpChunks0_15_45
  · exact lpChunks0_15_46
  · exact lpChunks0_15_47
  · exact lpChunks0_15_48
  · exact lpChunks0_15_49
  · exact lpChunks0_15_50
  · exact lpChunks0_15_51
  · exact lpChunks0_15_52
  · exact lpChunks0_15_53
  · exact lpChunks0_15_54
  · exact lpChunks0_15_55
  · exact lpChunks0_15_56
  · exact lpChunks0_15_57
  · exact lpChunks0_15_58
  · exact lpChunks0_15_59
  · exact lpChunks0_15_60
  · exact lpChunks0_15_61
  · exact lpChunks0_15_62
  · exact lpChunks0_15_63
def lpNodes0_15 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_15 := .leaf lpCombos0_15
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_15 lpCombos0_15 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_15[j]!)
    (by decide +kernel) lpAlls0_15 (by decide +kernel))

#print axioms lpNodes0_15

end UnionClosedBoundary.FiniteMask
