import CardinalityTenStrongOrbitCert0Leaf39Inputs
import CardinalityTenStrongOrbitCert0Leaf39Part0
import CardinalityTenStrongOrbitCert0Leaf39Part1
import CardinalityTenStrongOrbitCert0Leaf39Part2
import CardinalityTenStrongOrbitCert0Leaf39Part3
import CardinalityTenStrongOrbitCert0Leaf39Part4
import CardinalityTenStrongOrbitCert0Leaf39Part5
import CardinalityTenStrongOrbitCert0Leaf39Part6
import CardinalityTenStrongOrbitCert0Leaf39Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_39 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_39 j.val = lpChunkClaims0_39[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_39_0
  · exact lpChunks0_39_1
  · exact lpChunks0_39_2
  · exact lpChunks0_39_3
  · exact lpChunks0_39_4
  · exact lpChunks0_39_5
  · exact lpChunks0_39_6
  · exact lpChunks0_39_7
  · exact lpChunks0_39_8
  · exact lpChunks0_39_9
  · exact lpChunks0_39_10
  · exact lpChunks0_39_11
  · exact lpChunks0_39_12
  · exact lpChunks0_39_13
  · exact lpChunks0_39_14
  · exact lpChunks0_39_15
  · exact lpChunks0_39_16
  · exact lpChunks0_39_17
  · exact lpChunks0_39_18
  · exact lpChunks0_39_19
  · exact lpChunks0_39_20
  · exact lpChunks0_39_21
  · exact lpChunks0_39_22
  · exact lpChunks0_39_23
  · exact lpChunks0_39_24
  · exact lpChunks0_39_25
  · exact lpChunks0_39_26
  · exact lpChunks0_39_27
  · exact lpChunks0_39_28
  · exact lpChunks0_39_29
  · exact lpChunks0_39_30
  · exact lpChunks0_39_31
  · exact lpChunks0_39_32
  · exact lpChunks0_39_33
  · exact lpChunks0_39_34
  · exact lpChunks0_39_35
  · exact lpChunks0_39_36
  · exact lpChunks0_39_37
  · exact lpChunks0_39_38
  · exact lpChunks0_39_39
  · exact lpChunks0_39_40
  · exact lpChunks0_39_41
  · exact lpChunks0_39_42
  · exact lpChunks0_39_43
  · exact lpChunks0_39_44
  · exact lpChunks0_39_45
  · exact lpChunks0_39_46
  · exact lpChunks0_39_47
  · exact lpChunks0_39_48
  · exact lpChunks0_39_49
  · exact lpChunks0_39_50
  · exact lpChunks0_39_51
  · exact lpChunks0_39_52
  · exact lpChunks0_39_53
  · exact lpChunks0_39_54
  · exact lpChunks0_39_55
  · exact lpChunks0_39_56
  · exact lpChunks0_39_57
  · exact lpChunks0_39_58
  · exact lpChunks0_39_59
  · exact lpChunks0_39_60
  · exact lpChunks0_39_61
  · exact lpChunks0_39_62
  · exact lpChunks0_39_63
def lpNodes0_39 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_39 := .leaf lpCombos0_39
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_39 lpCombos0_39 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_39[j]!)
    (by decide +kernel) lpAlls0_39 (by decide +kernel))

#print axioms lpNodes0_39

end UnionClosedBoundary.FiniteMask
