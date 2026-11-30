import CardinalityTenStrongOrbitCert0Leaf25Inputs
import CardinalityTenStrongOrbitCert0Leaf25Part0
import CardinalityTenStrongOrbitCert0Leaf25Part1
import CardinalityTenStrongOrbitCert0Leaf25Part2
import CardinalityTenStrongOrbitCert0Leaf25Part3
import CardinalityTenStrongOrbitCert0Leaf25Part4
import CardinalityTenStrongOrbitCert0Leaf25Part5
import CardinalityTenStrongOrbitCert0Leaf25Part6
import CardinalityTenStrongOrbitCert0Leaf25Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_25 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_25 j.val = lpChunkClaims0_25[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_25_0
  · exact lpChunks0_25_1
  · exact lpChunks0_25_2
  · exact lpChunks0_25_3
  · exact lpChunks0_25_4
  · exact lpChunks0_25_5
  · exact lpChunks0_25_6
  · exact lpChunks0_25_7
  · exact lpChunks0_25_8
  · exact lpChunks0_25_9
  · exact lpChunks0_25_10
  · exact lpChunks0_25_11
  · exact lpChunks0_25_12
  · exact lpChunks0_25_13
  · exact lpChunks0_25_14
  · exact lpChunks0_25_15
  · exact lpChunks0_25_16
  · exact lpChunks0_25_17
  · exact lpChunks0_25_18
  · exact lpChunks0_25_19
  · exact lpChunks0_25_20
  · exact lpChunks0_25_21
  · exact lpChunks0_25_22
  · exact lpChunks0_25_23
  · exact lpChunks0_25_24
  · exact lpChunks0_25_25
  · exact lpChunks0_25_26
  · exact lpChunks0_25_27
  · exact lpChunks0_25_28
  · exact lpChunks0_25_29
  · exact lpChunks0_25_30
  · exact lpChunks0_25_31
  · exact lpChunks0_25_32
  · exact lpChunks0_25_33
  · exact lpChunks0_25_34
  · exact lpChunks0_25_35
  · exact lpChunks0_25_36
  · exact lpChunks0_25_37
  · exact lpChunks0_25_38
  · exact lpChunks0_25_39
  · exact lpChunks0_25_40
  · exact lpChunks0_25_41
  · exact lpChunks0_25_42
  · exact lpChunks0_25_43
  · exact lpChunks0_25_44
  · exact lpChunks0_25_45
  · exact lpChunks0_25_46
  · exact lpChunks0_25_47
  · exact lpChunks0_25_48
  · exact lpChunks0_25_49
  · exact lpChunks0_25_50
  · exact lpChunks0_25_51
  · exact lpChunks0_25_52
  · exact lpChunks0_25_53
  · exact lpChunks0_25_54
  · exact lpChunks0_25_55
  · exact lpChunks0_25_56
  · exact lpChunks0_25_57
  · exact lpChunks0_25_58
  · exact lpChunks0_25_59
  · exact lpChunks0_25_60
  · exact lpChunks0_25_61
  · exact lpChunks0_25_62
  · exact lpChunks0_25_63
def lpNodes0_25 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_25 := .leaf lpCombos0_25
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_25 lpCombos0_25 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_25[j]!)
    (by decide +kernel) lpAlls0_25 (by decide +kernel))

#print axioms lpNodes0_25

end UnionClosedBoundary.FiniteMask
