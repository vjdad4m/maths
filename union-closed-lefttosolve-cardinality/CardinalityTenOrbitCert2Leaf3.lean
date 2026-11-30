import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitCert2Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_3 : List ℤ := [-25, -38, -38, -32, -38, -32, -32, -13, -38, -32, -32, -13, -32, -13, -13, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -100, -69, -70, -27, -69, -28, -28, -5, -71, -28, -28, -5, -28, -5, -5, 0]
private theorem lpChunk2_3_0 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 0 = (-25:ℤ) := by decide +kernel
private theorem lpChunk2_3_1 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 1 = (-38:ℤ) := by decide +kernel
private theorem lpChunk2_3_2 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 2 = (-38:ℤ) := by decide +kernel
private theorem lpChunk2_3_3 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 3 = (-32:ℤ) := by decide +kernel
private theorem lpChunk2_3_4 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 4 = (-38:ℤ) := by decide +kernel
private theorem lpChunk2_3_5 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 5 = (-32:ℤ) := by decide +kernel
private theorem lpChunk2_3_6 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 6 = (-32:ℤ) := by decide +kernel
private theorem lpChunk2_3_7 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 7 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_3_8 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 8 = (-38:ℤ) := by decide +kernel
private theorem lpChunk2_3_9 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 9 = (-32:ℤ) := by decide +kernel
private theorem lpChunk2_3_10 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 10 = (-32:ℤ) := by decide +kernel
private theorem lpChunk2_3_11 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 11 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_3_12 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 12 = (-32:ℤ) := by decide +kernel
private theorem lpChunk2_3_13 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 13 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_3_14 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 14 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_3_15 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 15 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_3_16 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_17 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_18 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_19 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_20 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_21 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_22 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_23 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_24 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_25 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_26 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_27 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_28 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_29 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_30 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_31 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_32 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_33 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_34 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_35 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_36 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_37 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_38 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_39 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_40 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_41 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_42 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_43 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_44 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_45 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_46 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_47 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_3_48 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 48 = (-100:ℤ) := by decide +kernel
private theorem lpChunk2_3_49 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 49 = (-69:ℤ) := by decide +kernel
private theorem lpChunk2_3_50 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 50 = (-70:ℤ) := by decide +kernel
private theorem lpChunk2_3_51 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 51 = (-27:ℤ) := by decide +kernel
private theorem lpChunk2_3_52 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 52 = (-69:ℤ) := by decide +kernel
private theorem lpChunk2_3_53 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 53 = (-28:ℤ) := by decide +kernel
private theorem lpChunk2_3_54 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 54 = (-28:ℤ) := by decide +kernel
private theorem lpChunk2_3_55 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 55 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_3_56 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 56 = (-71:ℤ) := by decide +kernel
private theorem lpChunk2_3_57 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 57 = (-28:ℤ) := by decide +kernel
private theorem lpChunk2_3_58 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 58 = (-28:ℤ) := by decide +kernel
private theorem lpChunk2_3_59 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_3_60 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 60 = (-28:ℤ) := by decide +kernel
private theorem lpChunk2_3_61 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 61 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_3_62 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 62 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_3_63 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 63 = (0:ℤ) := by decide +kernel
private theorem lpAll2_3 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_3 j.val = lpChunkClaim2_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_3_0
  · exact lpChunk2_3_1
  · exact lpChunk2_3_2
  · exact lpChunk2_3_3
  · exact lpChunk2_3_4
  · exact lpChunk2_3_5
  · exact lpChunk2_3_6
  · exact lpChunk2_3_7
  · exact lpChunk2_3_8
  · exact lpChunk2_3_9
  · exact lpChunk2_3_10
  · exact lpChunk2_3_11
  · exact lpChunk2_3_12
  · exact lpChunk2_3_13
  · exact lpChunk2_3_14
  · exact lpChunk2_3_15
  · exact lpChunk2_3_16
  · exact lpChunk2_3_17
  · exact lpChunk2_3_18
  · exact lpChunk2_3_19
  · exact lpChunk2_3_20
  · exact lpChunk2_3_21
  · exact lpChunk2_3_22
  · exact lpChunk2_3_23
  · exact lpChunk2_3_24
  · exact lpChunk2_3_25
  · exact lpChunk2_3_26
  · exact lpChunk2_3_27
  · exact lpChunk2_3_28
  · exact lpChunk2_3_29
  · exact lpChunk2_3_30
  · exact lpChunk2_3_31
  · exact lpChunk2_3_32
  · exact lpChunk2_3_33
  · exact lpChunk2_3_34
  · exact lpChunk2_3_35
  · exact lpChunk2_3_36
  · exact lpChunk2_3_37
  · exact lpChunk2_3_38
  · exact lpChunk2_3_39
  · exact lpChunk2_3_40
  · exact lpChunk2_3_41
  · exact lpChunk2_3_42
  · exact lpChunk2_3_43
  · exact lpChunk2_3_44
  · exact lpChunk2_3_45
  · exact lpChunk2_3_46
  · exact lpChunk2_3_47
  · exact lpChunk2_3_48
  · exact lpChunk2_3_49
  · exact lpChunk2_3_50
  · exact lpChunk2_3_51
  · exact lpChunk2_3_52
  · exact lpChunk2_3_53
  · exact lpChunk2_3_54
  · exact lpChunk2_3_55
  · exact lpChunk2_3_56
  · exact lpChunk2_3_57
  · exact lpChunk2_3_58
  · exact lpChunk2_3_59
  · exact lpChunk2_3_60
  · exact lpChunk2_3_61
  · exact lpChunk2_3_62
  · exact lpChunk2_3_63
def lpNode2_3 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_3 := .leaf lpCombo2_3
  (lpPass_from_cached_chunks tenOrbitShape2 (shapeKnown 10 tenOrbitShape2) lpAssume2_3 lpCombo2_3 tenOrbitSlotMask2 tenOrbitSlotMask2_checked (fun j => lpChunkClaim2_3[j]!)
    (by decide +kernel) lpAll2_3 (by decide +kernel))

#print axioms lpNode2_3

end UnionClosedBoundary.FiniteMask
