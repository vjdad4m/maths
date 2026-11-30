import CardinalityTenStrongOrbitCert0Leaf38Inputs
import CardinalityTenStrongOrbitCert0Leaf38Part0
import CardinalityTenStrongOrbitCert0Leaf38Part1
import CardinalityTenStrongOrbitCert0Leaf38Part2
import CardinalityTenStrongOrbitCert0Leaf38Part3
import CardinalityTenStrongOrbitCert0Leaf38Part4
import CardinalityTenStrongOrbitCert0Leaf38Part5
import CardinalityTenStrongOrbitCert0Leaf38Part6
import CardinalityTenStrongOrbitCert0Leaf38Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_38 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_38 j.val = lpChunkClaims0_38[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_38_0
  · exact lpChunks0_38_1
  · exact lpChunks0_38_2
  · exact lpChunks0_38_3
  · exact lpChunks0_38_4
  · exact lpChunks0_38_5
  · exact lpChunks0_38_6
  · exact lpChunks0_38_7
  · exact lpChunks0_38_8
  · exact lpChunks0_38_9
  · exact lpChunks0_38_10
  · exact lpChunks0_38_11
  · exact lpChunks0_38_12
  · exact lpChunks0_38_13
  · exact lpChunks0_38_14
  · exact lpChunks0_38_15
  · exact lpChunks0_38_16
  · exact lpChunks0_38_17
  · exact lpChunks0_38_18
  · exact lpChunks0_38_19
  · exact lpChunks0_38_20
  · exact lpChunks0_38_21
  · exact lpChunks0_38_22
  · exact lpChunks0_38_23
  · exact lpChunks0_38_24
  · exact lpChunks0_38_25
  · exact lpChunks0_38_26
  · exact lpChunks0_38_27
  · exact lpChunks0_38_28
  · exact lpChunks0_38_29
  · exact lpChunks0_38_30
  · exact lpChunks0_38_31
  · exact lpChunks0_38_32
  · exact lpChunks0_38_33
  · exact lpChunks0_38_34
  · exact lpChunks0_38_35
  · exact lpChunks0_38_36
  · exact lpChunks0_38_37
  · exact lpChunks0_38_38
  · exact lpChunks0_38_39
  · exact lpChunks0_38_40
  · exact lpChunks0_38_41
  · exact lpChunks0_38_42
  · exact lpChunks0_38_43
  · exact lpChunks0_38_44
  · exact lpChunks0_38_45
  · exact lpChunks0_38_46
  · exact lpChunks0_38_47
  · exact lpChunks0_38_48
  · exact lpChunks0_38_49
  · exact lpChunks0_38_50
  · exact lpChunks0_38_51
  · exact lpChunks0_38_52
  · exact lpChunks0_38_53
  · exact lpChunks0_38_54
  · exact lpChunks0_38_55
  · exact lpChunks0_38_56
  · exact lpChunks0_38_57
  · exact lpChunks0_38_58
  · exact lpChunks0_38_59
  · exact lpChunks0_38_60
  · exact lpChunks0_38_61
  · exact lpChunks0_38_62
  · exact lpChunks0_38_63
def lpNodes0_38 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_38 := .leaf lpCombos0_38
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_38 lpCombos0_38 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_38[j]!)
    (by decide +kernel) lpAlls0_38 (by decide +kernel))

#print axioms lpNodes0_38

end UnionClosedBoundary.FiniteMask
