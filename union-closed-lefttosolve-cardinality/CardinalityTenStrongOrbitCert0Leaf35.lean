import CardinalityTenStrongOrbitCert0Leaf35Inputs
import CardinalityTenStrongOrbitCert0Leaf35Part0
import CardinalityTenStrongOrbitCert0Leaf35Part1
import CardinalityTenStrongOrbitCert0Leaf35Part2
import CardinalityTenStrongOrbitCert0Leaf35Part3
import CardinalityTenStrongOrbitCert0Leaf35Part4
import CardinalityTenStrongOrbitCert0Leaf35Part5
import CardinalityTenStrongOrbitCert0Leaf35Part6
import CardinalityTenStrongOrbitCert0Leaf35Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_35 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_35 j.val = lpChunkClaims0_35[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_35_0
  · exact lpChunks0_35_1
  · exact lpChunks0_35_2
  · exact lpChunks0_35_3
  · exact lpChunks0_35_4
  · exact lpChunks0_35_5
  · exact lpChunks0_35_6
  · exact lpChunks0_35_7
  · exact lpChunks0_35_8
  · exact lpChunks0_35_9
  · exact lpChunks0_35_10
  · exact lpChunks0_35_11
  · exact lpChunks0_35_12
  · exact lpChunks0_35_13
  · exact lpChunks0_35_14
  · exact lpChunks0_35_15
  · exact lpChunks0_35_16
  · exact lpChunks0_35_17
  · exact lpChunks0_35_18
  · exact lpChunks0_35_19
  · exact lpChunks0_35_20
  · exact lpChunks0_35_21
  · exact lpChunks0_35_22
  · exact lpChunks0_35_23
  · exact lpChunks0_35_24
  · exact lpChunks0_35_25
  · exact lpChunks0_35_26
  · exact lpChunks0_35_27
  · exact lpChunks0_35_28
  · exact lpChunks0_35_29
  · exact lpChunks0_35_30
  · exact lpChunks0_35_31
  · exact lpChunks0_35_32
  · exact lpChunks0_35_33
  · exact lpChunks0_35_34
  · exact lpChunks0_35_35
  · exact lpChunks0_35_36
  · exact lpChunks0_35_37
  · exact lpChunks0_35_38
  · exact lpChunks0_35_39
  · exact lpChunks0_35_40
  · exact lpChunks0_35_41
  · exact lpChunks0_35_42
  · exact lpChunks0_35_43
  · exact lpChunks0_35_44
  · exact lpChunks0_35_45
  · exact lpChunks0_35_46
  · exact lpChunks0_35_47
  · exact lpChunks0_35_48
  · exact lpChunks0_35_49
  · exact lpChunks0_35_50
  · exact lpChunks0_35_51
  · exact lpChunks0_35_52
  · exact lpChunks0_35_53
  · exact lpChunks0_35_54
  · exact lpChunks0_35_55
  · exact lpChunks0_35_56
  · exact lpChunks0_35_57
  · exact lpChunks0_35_58
  · exact lpChunks0_35_59
  · exact lpChunks0_35_60
  · exact lpChunks0_35_61
  · exact lpChunks0_35_62
  · exact lpChunks0_35_63
def lpNodes0_35 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_35 := .leaf lpCombos0_35
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_35 lpCombos0_35 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_35[j]!)
    (by decide +kernel) lpAlls0_35 (by decide +kernel))

#print axioms lpNodes0_35

end UnionClosedBoundary.FiniteMask
