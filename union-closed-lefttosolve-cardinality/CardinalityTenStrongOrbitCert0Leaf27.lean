import CardinalityTenStrongOrbitCert0Leaf27Inputs
import CardinalityTenStrongOrbitCert0Leaf27Part0
import CardinalityTenStrongOrbitCert0Leaf27Part1
import CardinalityTenStrongOrbitCert0Leaf27Part2
import CardinalityTenStrongOrbitCert0Leaf27Part3
import CardinalityTenStrongOrbitCert0Leaf27Part4
import CardinalityTenStrongOrbitCert0Leaf27Part5
import CardinalityTenStrongOrbitCert0Leaf27Part6
import CardinalityTenStrongOrbitCert0Leaf27Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_27 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_27 j.val = lpChunkClaims0_27[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_27_0
  · exact lpChunks0_27_1
  · exact lpChunks0_27_2
  · exact lpChunks0_27_3
  · exact lpChunks0_27_4
  · exact lpChunks0_27_5
  · exact lpChunks0_27_6
  · exact lpChunks0_27_7
  · exact lpChunks0_27_8
  · exact lpChunks0_27_9
  · exact lpChunks0_27_10
  · exact lpChunks0_27_11
  · exact lpChunks0_27_12
  · exact lpChunks0_27_13
  · exact lpChunks0_27_14
  · exact lpChunks0_27_15
  · exact lpChunks0_27_16
  · exact lpChunks0_27_17
  · exact lpChunks0_27_18
  · exact lpChunks0_27_19
  · exact lpChunks0_27_20
  · exact lpChunks0_27_21
  · exact lpChunks0_27_22
  · exact lpChunks0_27_23
  · exact lpChunks0_27_24
  · exact lpChunks0_27_25
  · exact lpChunks0_27_26
  · exact lpChunks0_27_27
  · exact lpChunks0_27_28
  · exact lpChunks0_27_29
  · exact lpChunks0_27_30
  · exact lpChunks0_27_31
  · exact lpChunks0_27_32
  · exact lpChunks0_27_33
  · exact lpChunks0_27_34
  · exact lpChunks0_27_35
  · exact lpChunks0_27_36
  · exact lpChunks0_27_37
  · exact lpChunks0_27_38
  · exact lpChunks0_27_39
  · exact lpChunks0_27_40
  · exact lpChunks0_27_41
  · exact lpChunks0_27_42
  · exact lpChunks0_27_43
  · exact lpChunks0_27_44
  · exact lpChunks0_27_45
  · exact lpChunks0_27_46
  · exact lpChunks0_27_47
  · exact lpChunks0_27_48
  · exact lpChunks0_27_49
  · exact lpChunks0_27_50
  · exact lpChunks0_27_51
  · exact lpChunks0_27_52
  · exact lpChunks0_27_53
  · exact lpChunks0_27_54
  · exact lpChunks0_27_55
  · exact lpChunks0_27_56
  · exact lpChunks0_27_57
  · exact lpChunks0_27_58
  · exact lpChunks0_27_59
  · exact lpChunks0_27_60
  · exact lpChunks0_27_61
  · exact lpChunks0_27_62
  · exact lpChunks0_27_63
def lpNodes0_27 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_27 := .leaf lpCombos0_27
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_27 lpCombos0_27 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_27[j]!)
    (by decide +kernel) lpAlls0_27 (by decide +kernel))

#print axioms lpNodes0_27

end UnionClosedBoundary.FiniteMask
