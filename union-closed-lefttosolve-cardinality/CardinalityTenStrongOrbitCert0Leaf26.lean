import CardinalityTenStrongOrbitCert0Leaf26Inputs
import CardinalityTenStrongOrbitCert0Leaf26Part0
import CardinalityTenStrongOrbitCert0Leaf26Part1
import CardinalityTenStrongOrbitCert0Leaf26Part2
import CardinalityTenStrongOrbitCert0Leaf26Part3
import CardinalityTenStrongOrbitCert0Leaf26Part4
import CardinalityTenStrongOrbitCert0Leaf26Part5
import CardinalityTenStrongOrbitCert0Leaf26Part6
import CardinalityTenStrongOrbitCert0Leaf26Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_26 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_26 j.val = lpChunkClaims0_26[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_26_0
  · exact lpChunks0_26_1
  · exact lpChunks0_26_2
  · exact lpChunks0_26_3
  · exact lpChunks0_26_4
  · exact lpChunks0_26_5
  · exact lpChunks0_26_6
  · exact lpChunks0_26_7
  · exact lpChunks0_26_8
  · exact lpChunks0_26_9
  · exact lpChunks0_26_10
  · exact lpChunks0_26_11
  · exact lpChunks0_26_12
  · exact lpChunks0_26_13
  · exact lpChunks0_26_14
  · exact lpChunks0_26_15
  · exact lpChunks0_26_16
  · exact lpChunks0_26_17
  · exact lpChunks0_26_18
  · exact lpChunks0_26_19
  · exact lpChunks0_26_20
  · exact lpChunks0_26_21
  · exact lpChunks0_26_22
  · exact lpChunks0_26_23
  · exact lpChunks0_26_24
  · exact lpChunks0_26_25
  · exact lpChunks0_26_26
  · exact lpChunks0_26_27
  · exact lpChunks0_26_28
  · exact lpChunks0_26_29
  · exact lpChunks0_26_30
  · exact lpChunks0_26_31
  · exact lpChunks0_26_32
  · exact lpChunks0_26_33
  · exact lpChunks0_26_34
  · exact lpChunks0_26_35
  · exact lpChunks0_26_36
  · exact lpChunks0_26_37
  · exact lpChunks0_26_38
  · exact lpChunks0_26_39
  · exact lpChunks0_26_40
  · exact lpChunks0_26_41
  · exact lpChunks0_26_42
  · exact lpChunks0_26_43
  · exact lpChunks0_26_44
  · exact lpChunks0_26_45
  · exact lpChunks0_26_46
  · exact lpChunks0_26_47
  · exact lpChunks0_26_48
  · exact lpChunks0_26_49
  · exact lpChunks0_26_50
  · exact lpChunks0_26_51
  · exact lpChunks0_26_52
  · exact lpChunks0_26_53
  · exact lpChunks0_26_54
  · exact lpChunks0_26_55
  · exact lpChunks0_26_56
  · exact lpChunks0_26_57
  · exact lpChunks0_26_58
  · exact lpChunks0_26_59
  · exact lpChunks0_26_60
  · exact lpChunks0_26_61
  · exact lpChunks0_26_62
  · exact lpChunks0_26_63
def lpNodes0_26 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_26 := .leaf lpCombos0_26
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_26 lpCombos0_26 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_26[j]!)
    (by decide +kernel) lpAlls0_26 (by decide +kernel))

#print axioms lpNodes0_26

end UnionClosedBoundary.FiniteMask
