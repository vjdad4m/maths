import CardinalityTenStrongOrbitCert0Leaf11Inputs
import CardinalityTenStrongOrbitCert0Leaf11Part0
import CardinalityTenStrongOrbitCert0Leaf11Part1
import CardinalityTenStrongOrbitCert0Leaf11Part2
import CardinalityTenStrongOrbitCert0Leaf11Part3
import CardinalityTenStrongOrbitCert0Leaf11Part4
import CardinalityTenStrongOrbitCert0Leaf11Part5
import CardinalityTenStrongOrbitCert0Leaf11Part6
import CardinalityTenStrongOrbitCert0Leaf11Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_11 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_11 j.val = lpChunkClaims0_11[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_11_0
  · exact lpChunks0_11_1
  · exact lpChunks0_11_2
  · exact lpChunks0_11_3
  · exact lpChunks0_11_4
  · exact lpChunks0_11_5
  · exact lpChunks0_11_6
  · exact lpChunks0_11_7
  · exact lpChunks0_11_8
  · exact lpChunks0_11_9
  · exact lpChunks0_11_10
  · exact lpChunks0_11_11
  · exact lpChunks0_11_12
  · exact lpChunks0_11_13
  · exact lpChunks0_11_14
  · exact lpChunks0_11_15
  · exact lpChunks0_11_16
  · exact lpChunks0_11_17
  · exact lpChunks0_11_18
  · exact lpChunks0_11_19
  · exact lpChunks0_11_20
  · exact lpChunks0_11_21
  · exact lpChunks0_11_22
  · exact lpChunks0_11_23
  · exact lpChunks0_11_24
  · exact lpChunks0_11_25
  · exact lpChunks0_11_26
  · exact lpChunks0_11_27
  · exact lpChunks0_11_28
  · exact lpChunks0_11_29
  · exact lpChunks0_11_30
  · exact lpChunks0_11_31
  · exact lpChunks0_11_32
  · exact lpChunks0_11_33
  · exact lpChunks0_11_34
  · exact lpChunks0_11_35
  · exact lpChunks0_11_36
  · exact lpChunks0_11_37
  · exact lpChunks0_11_38
  · exact lpChunks0_11_39
  · exact lpChunks0_11_40
  · exact lpChunks0_11_41
  · exact lpChunks0_11_42
  · exact lpChunks0_11_43
  · exact lpChunks0_11_44
  · exact lpChunks0_11_45
  · exact lpChunks0_11_46
  · exact lpChunks0_11_47
  · exact lpChunks0_11_48
  · exact lpChunks0_11_49
  · exact lpChunks0_11_50
  · exact lpChunks0_11_51
  · exact lpChunks0_11_52
  · exact lpChunks0_11_53
  · exact lpChunks0_11_54
  · exact lpChunks0_11_55
  · exact lpChunks0_11_56
  · exact lpChunks0_11_57
  · exact lpChunks0_11_58
  · exact lpChunks0_11_59
  · exact lpChunks0_11_60
  · exact lpChunks0_11_61
  · exact lpChunks0_11_62
  · exact lpChunks0_11_63
def lpNodes0_11 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_11 := .leaf lpCombos0_11
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_11 lpCombos0_11 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_11[j]!)
    (by decide +kernel) lpAlls0_11 (by decide +kernel))

#print axioms lpNodes0_11

end UnionClosedBoundary.FiniteMask
