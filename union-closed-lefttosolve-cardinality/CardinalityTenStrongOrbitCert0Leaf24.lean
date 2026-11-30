import CardinalityTenStrongOrbitCert0Leaf24Inputs
import CardinalityTenStrongOrbitCert0Leaf24Part0
import CardinalityTenStrongOrbitCert0Leaf24Part1
import CardinalityTenStrongOrbitCert0Leaf24Part2
import CardinalityTenStrongOrbitCert0Leaf24Part3
import CardinalityTenStrongOrbitCert0Leaf24Part4
import CardinalityTenStrongOrbitCert0Leaf24Part5
import CardinalityTenStrongOrbitCert0Leaf24Part6
import CardinalityTenStrongOrbitCert0Leaf24Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_24 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_24 j.val = lpChunkClaims0_24[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_24_0
  · exact lpChunks0_24_1
  · exact lpChunks0_24_2
  · exact lpChunks0_24_3
  · exact lpChunks0_24_4
  · exact lpChunks0_24_5
  · exact lpChunks0_24_6
  · exact lpChunks0_24_7
  · exact lpChunks0_24_8
  · exact lpChunks0_24_9
  · exact lpChunks0_24_10
  · exact lpChunks0_24_11
  · exact lpChunks0_24_12
  · exact lpChunks0_24_13
  · exact lpChunks0_24_14
  · exact lpChunks0_24_15
  · exact lpChunks0_24_16
  · exact lpChunks0_24_17
  · exact lpChunks0_24_18
  · exact lpChunks0_24_19
  · exact lpChunks0_24_20
  · exact lpChunks0_24_21
  · exact lpChunks0_24_22
  · exact lpChunks0_24_23
  · exact lpChunks0_24_24
  · exact lpChunks0_24_25
  · exact lpChunks0_24_26
  · exact lpChunks0_24_27
  · exact lpChunks0_24_28
  · exact lpChunks0_24_29
  · exact lpChunks0_24_30
  · exact lpChunks0_24_31
  · exact lpChunks0_24_32
  · exact lpChunks0_24_33
  · exact lpChunks0_24_34
  · exact lpChunks0_24_35
  · exact lpChunks0_24_36
  · exact lpChunks0_24_37
  · exact lpChunks0_24_38
  · exact lpChunks0_24_39
  · exact lpChunks0_24_40
  · exact lpChunks0_24_41
  · exact lpChunks0_24_42
  · exact lpChunks0_24_43
  · exact lpChunks0_24_44
  · exact lpChunks0_24_45
  · exact lpChunks0_24_46
  · exact lpChunks0_24_47
  · exact lpChunks0_24_48
  · exact lpChunks0_24_49
  · exact lpChunks0_24_50
  · exact lpChunks0_24_51
  · exact lpChunks0_24_52
  · exact lpChunks0_24_53
  · exact lpChunks0_24_54
  · exact lpChunks0_24_55
  · exact lpChunks0_24_56
  · exact lpChunks0_24_57
  · exact lpChunks0_24_58
  · exact lpChunks0_24_59
  · exact lpChunks0_24_60
  · exact lpChunks0_24_61
  · exact lpChunks0_24_62
  · exact lpChunks0_24_63
def lpNodes0_24 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_24 := .leaf lpCombos0_24
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_24 lpCombos0_24 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_24[j]!)
    (by decide +kernel) lpAlls0_24 (by decide +kernel))

#print axioms lpNodes0_24

end UnionClosedBoundary.FiniteMask
