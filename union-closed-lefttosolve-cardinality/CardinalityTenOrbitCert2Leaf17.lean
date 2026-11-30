import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitCert2Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_17 : List ℤ := [-13, -42, -13, -39, -12, -44, -3, -17, -44, -90, -23, -68, -27, -64, -9, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -13, -27, -2, -7, -1, -7, 0, 0, -26, -48, -3, -14, -3, -21, 0, 0]
private theorem lpChunk2_17_0 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 0 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_17_1 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 1 = (-42:ℤ) := by decide +kernel
private theorem lpChunk2_17_2 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 2 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_17_3 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 3 = (-39:ℤ) := by decide +kernel
private theorem lpChunk2_17_4 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 4 = (-12:ℤ) := by decide +kernel
private theorem lpChunk2_17_5 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 5 = (-44:ℤ) := by decide +kernel
private theorem lpChunk2_17_6 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 6 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_17_7 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 7 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_17_8 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 8 = (-44:ℤ) := by decide +kernel
private theorem lpChunk2_17_9 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 9 = (-90:ℤ) := by decide +kernel
private theorem lpChunk2_17_10 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 10 = (-23:ℤ) := by decide +kernel
private theorem lpChunk2_17_11 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 11 = (-68:ℤ) := by decide +kernel
private theorem lpChunk2_17_12 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 12 = (-27:ℤ) := by decide +kernel
private theorem lpChunk2_17_13 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 13 = (-64:ℤ) := by decide +kernel
private theorem lpChunk2_17_14 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 14 = (-9:ℤ) := by decide +kernel
private theorem lpChunk2_17_15 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 15 = (-25:ℤ) := by decide +kernel
private theorem lpChunk2_17_16 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_17 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_18 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_19 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_20 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_21 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_22 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_23 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_24 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_25 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_26 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_27 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_28 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_29 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_30 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_31 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_32 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_33 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_34 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_35 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_36 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_37 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_38 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_39 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_40 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_41 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_42 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_43 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_44 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_45 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_46 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_47 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_48 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 48 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_17_49 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 49 = (-27:ℤ) := by decide +kernel
private theorem lpChunk2_17_50 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_17_51 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 51 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_17_52 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_17_53 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 53 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_17_54 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_55 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_56 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 56 = (-26:ℤ) := by decide +kernel
private theorem lpChunk2_17_57 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 57 = (-48:ℤ) := by decide +kernel
private theorem lpChunk2_17_58 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 58 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_17_59 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 59 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_17_60 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 60 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_17_61 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 61 = (-21:ℤ) := by decide +kernel
private theorem lpChunk2_17_62 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_17_63 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 63 = (0:ℤ) := by decide +kernel
private theorem lpAll2_17 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_17 j.val = lpChunkClaim2_17[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_17_0
  · exact lpChunk2_17_1
  · exact lpChunk2_17_2
  · exact lpChunk2_17_3
  · exact lpChunk2_17_4
  · exact lpChunk2_17_5
  · exact lpChunk2_17_6
  · exact lpChunk2_17_7
  · exact lpChunk2_17_8
  · exact lpChunk2_17_9
  · exact lpChunk2_17_10
  · exact lpChunk2_17_11
  · exact lpChunk2_17_12
  · exact lpChunk2_17_13
  · exact lpChunk2_17_14
  · exact lpChunk2_17_15
  · exact lpChunk2_17_16
  · exact lpChunk2_17_17
  · exact lpChunk2_17_18
  · exact lpChunk2_17_19
  · exact lpChunk2_17_20
  · exact lpChunk2_17_21
  · exact lpChunk2_17_22
  · exact lpChunk2_17_23
  · exact lpChunk2_17_24
  · exact lpChunk2_17_25
  · exact lpChunk2_17_26
  · exact lpChunk2_17_27
  · exact lpChunk2_17_28
  · exact lpChunk2_17_29
  · exact lpChunk2_17_30
  · exact lpChunk2_17_31
  · exact lpChunk2_17_32
  · exact lpChunk2_17_33
  · exact lpChunk2_17_34
  · exact lpChunk2_17_35
  · exact lpChunk2_17_36
  · exact lpChunk2_17_37
  · exact lpChunk2_17_38
  · exact lpChunk2_17_39
  · exact lpChunk2_17_40
  · exact lpChunk2_17_41
  · exact lpChunk2_17_42
  · exact lpChunk2_17_43
  · exact lpChunk2_17_44
  · exact lpChunk2_17_45
  · exact lpChunk2_17_46
  · exact lpChunk2_17_47
  · exact lpChunk2_17_48
  · exact lpChunk2_17_49
  · exact lpChunk2_17_50
  · exact lpChunk2_17_51
  · exact lpChunk2_17_52
  · exact lpChunk2_17_53
  · exact lpChunk2_17_54
  · exact lpChunk2_17_55
  · exact lpChunk2_17_56
  · exact lpChunk2_17_57
  · exact lpChunk2_17_58
  · exact lpChunk2_17_59
  · exact lpChunk2_17_60
  · exact lpChunk2_17_61
  · exact lpChunk2_17_62
  · exact lpChunk2_17_63
def lpNode2_17 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_17 := .leaf lpCombo2_17
  (lpPass_from_cached_chunks tenOrbitShape2 (shapeKnown 10 tenOrbitShape2) lpAssume2_17 lpCombo2_17 tenOrbitSlotMask2 tenOrbitSlotMask2_checked (fun j => lpChunkClaim2_17[j]!)
    (by decide +kernel) lpAll2_17 (by decide +kernel))

#print axioms lpNode2_17

end UnionClosedBoundary.FiniteMask
