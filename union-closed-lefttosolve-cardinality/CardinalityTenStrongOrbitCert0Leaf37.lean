import CardinalityTenStrongOrbitCert0Leaf37Inputs
import CardinalityTenStrongOrbitCert0Leaf37Part0
import CardinalityTenStrongOrbitCert0Leaf37Part1
import CardinalityTenStrongOrbitCert0Leaf37Part2
import CardinalityTenStrongOrbitCert0Leaf37Part3
import CardinalityTenStrongOrbitCert0Leaf37Part4
import CardinalityTenStrongOrbitCert0Leaf37Part5
import CardinalityTenStrongOrbitCert0Leaf37Part6
import CardinalityTenStrongOrbitCert0Leaf37Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_37 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_37 j.val = lpChunkClaims0_37[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_37_0
  · exact lpChunks0_37_1
  · exact lpChunks0_37_2
  · exact lpChunks0_37_3
  · exact lpChunks0_37_4
  · exact lpChunks0_37_5
  · exact lpChunks0_37_6
  · exact lpChunks0_37_7
  · exact lpChunks0_37_8
  · exact lpChunks0_37_9
  · exact lpChunks0_37_10
  · exact lpChunks0_37_11
  · exact lpChunks0_37_12
  · exact lpChunks0_37_13
  · exact lpChunks0_37_14
  · exact lpChunks0_37_15
  · exact lpChunks0_37_16
  · exact lpChunks0_37_17
  · exact lpChunks0_37_18
  · exact lpChunks0_37_19
  · exact lpChunks0_37_20
  · exact lpChunks0_37_21
  · exact lpChunks0_37_22
  · exact lpChunks0_37_23
  · exact lpChunks0_37_24
  · exact lpChunks0_37_25
  · exact lpChunks0_37_26
  · exact lpChunks0_37_27
  · exact lpChunks0_37_28
  · exact lpChunks0_37_29
  · exact lpChunks0_37_30
  · exact lpChunks0_37_31
  · exact lpChunks0_37_32
  · exact lpChunks0_37_33
  · exact lpChunks0_37_34
  · exact lpChunks0_37_35
  · exact lpChunks0_37_36
  · exact lpChunks0_37_37
  · exact lpChunks0_37_38
  · exact lpChunks0_37_39
  · exact lpChunks0_37_40
  · exact lpChunks0_37_41
  · exact lpChunks0_37_42
  · exact lpChunks0_37_43
  · exact lpChunks0_37_44
  · exact lpChunks0_37_45
  · exact lpChunks0_37_46
  · exact lpChunks0_37_47
  · exact lpChunks0_37_48
  · exact lpChunks0_37_49
  · exact lpChunks0_37_50
  · exact lpChunks0_37_51
  · exact lpChunks0_37_52
  · exact lpChunks0_37_53
  · exact lpChunks0_37_54
  · exact lpChunks0_37_55
  · exact lpChunks0_37_56
  · exact lpChunks0_37_57
  · exact lpChunks0_37_58
  · exact lpChunks0_37_59
  · exact lpChunks0_37_60
  · exact lpChunks0_37_61
  · exact lpChunks0_37_62
  · exact lpChunks0_37_63
def lpNodes0_37 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_37 := .leaf lpCombos0_37
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_37 lpCombos0_37 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_37[j]!)
    (by decide +kernel) lpAlls0_37 (by decide +kernel))

#print axioms lpNodes0_37

end UnionClosedBoundary.FiniteMask
