import CardinalityTenStrongOrbitCert0Leaf30Inputs
import CardinalityTenStrongOrbitCert0Leaf30Part0
import CardinalityTenStrongOrbitCert0Leaf30Part1
import CardinalityTenStrongOrbitCert0Leaf30Part2
import CardinalityTenStrongOrbitCert0Leaf30Part3
import CardinalityTenStrongOrbitCert0Leaf30Part4
import CardinalityTenStrongOrbitCert0Leaf30Part5
import CardinalityTenStrongOrbitCert0Leaf30Part6
import CardinalityTenStrongOrbitCert0Leaf30Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_30 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_30 j.val = lpChunkClaims0_30[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_30_0
  · exact lpChunks0_30_1
  · exact lpChunks0_30_2
  · exact lpChunks0_30_3
  · exact lpChunks0_30_4
  · exact lpChunks0_30_5
  · exact lpChunks0_30_6
  · exact lpChunks0_30_7
  · exact lpChunks0_30_8
  · exact lpChunks0_30_9
  · exact lpChunks0_30_10
  · exact lpChunks0_30_11
  · exact lpChunks0_30_12
  · exact lpChunks0_30_13
  · exact lpChunks0_30_14
  · exact lpChunks0_30_15
  · exact lpChunks0_30_16
  · exact lpChunks0_30_17
  · exact lpChunks0_30_18
  · exact lpChunks0_30_19
  · exact lpChunks0_30_20
  · exact lpChunks0_30_21
  · exact lpChunks0_30_22
  · exact lpChunks0_30_23
  · exact lpChunks0_30_24
  · exact lpChunks0_30_25
  · exact lpChunks0_30_26
  · exact lpChunks0_30_27
  · exact lpChunks0_30_28
  · exact lpChunks0_30_29
  · exact lpChunks0_30_30
  · exact lpChunks0_30_31
  · exact lpChunks0_30_32
  · exact lpChunks0_30_33
  · exact lpChunks0_30_34
  · exact lpChunks0_30_35
  · exact lpChunks0_30_36
  · exact lpChunks0_30_37
  · exact lpChunks0_30_38
  · exact lpChunks0_30_39
  · exact lpChunks0_30_40
  · exact lpChunks0_30_41
  · exact lpChunks0_30_42
  · exact lpChunks0_30_43
  · exact lpChunks0_30_44
  · exact lpChunks0_30_45
  · exact lpChunks0_30_46
  · exact lpChunks0_30_47
  · exact lpChunks0_30_48
  · exact lpChunks0_30_49
  · exact lpChunks0_30_50
  · exact lpChunks0_30_51
  · exact lpChunks0_30_52
  · exact lpChunks0_30_53
  · exact lpChunks0_30_54
  · exact lpChunks0_30_55
  · exact lpChunks0_30_56
  · exact lpChunks0_30_57
  · exact lpChunks0_30_58
  · exact lpChunks0_30_59
  · exact lpChunks0_30_60
  · exact lpChunks0_30_61
  · exact lpChunks0_30_62
  · exact lpChunks0_30_63
def lpNodes0_30 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_30 := .leaf lpCombos0_30
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_30 lpCombos0_30 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_30[j]!)
    (by decide +kernel) lpAlls0_30 (by decide +kernel))

#print axioms lpNodes0_30

end UnionClosedBoundary.FiniteMask
