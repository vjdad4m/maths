import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitCert2Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_14 : List ℤ := [-1, -5, -4, -14, -11, -24, -24, -37, -11, -24, -24, -37, -33, -53, -52, -66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -8, -8, -8, -13, -17, -17, -13, -14, -17, -17, -20, -23, -30, -30, -38]
private theorem lpChunk2_14_0 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_14_1 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 1 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_14_2 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 2 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_14_3 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 3 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_14_4 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 4 = (-11:ℤ) := by decide +kernel
private theorem lpChunk2_14_5 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 5 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_14_6 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 6 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_14_7 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 7 = (-37:ℤ) := by decide +kernel
private theorem lpChunk2_14_8 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 8 = (-11:ℤ) := by decide +kernel
private theorem lpChunk2_14_9 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 9 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_14_10 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 10 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_14_11 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 11 = (-37:ℤ) := by decide +kernel
private theorem lpChunk2_14_12 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 12 = (-33:ℤ) := by decide +kernel
private theorem lpChunk2_14_13 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 13 = (-53:ℤ) := by decide +kernel
private theorem lpChunk2_14_14 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 14 = (-52:ℤ) := by decide +kernel
private theorem lpChunk2_14_15 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 15 = (-66:ℤ) := by decide +kernel
private theorem lpChunk2_14_16 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_17 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_18 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_19 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_20 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_21 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_22 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_23 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_24 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_25 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_26 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_27 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_28 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_29 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_30 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_31 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_32 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_33 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_34 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_35 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_36 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_37 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_38 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_39 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_40 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_41 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_42 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_43 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_44 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_45 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_46 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_47 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_48 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_14_49 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 49 = (-8:ℤ) := by decide +kernel
private theorem lpChunk2_14_50 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 50 = (-8:ℤ) := by decide +kernel
private theorem lpChunk2_14_51 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 51 = (-8:ℤ) := by decide +kernel
private theorem lpChunk2_14_52 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 52 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_14_53 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 53 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_14_54 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 54 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_14_55 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 55 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_14_56 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 56 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_14_57 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 57 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_14_58 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 58 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_14_59 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 59 = (-20:ℤ) := by decide +kernel
private theorem lpChunk2_14_60 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 60 = (-23:ℤ) := by decide +kernel
private theorem lpChunk2_14_61 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 61 = (-30:ℤ) := by decide +kernel
private theorem lpChunk2_14_62 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 62 = (-30:ℤ) := by decide +kernel
private theorem lpChunk2_14_63 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 63 = (-38:ℤ) := by decide +kernel
private theorem lpAll2_14 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_14 j.val = lpChunkClaim2_14[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_14_0
  · exact lpChunk2_14_1
  · exact lpChunk2_14_2
  · exact lpChunk2_14_3
  · exact lpChunk2_14_4
  · exact lpChunk2_14_5
  · exact lpChunk2_14_6
  · exact lpChunk2_14_7
  · exact lpChunk2_14_8
  · exact lpChunk2_14_9
  · exact lpChunk2_14_10
  · exact lpChunk2_14_11
  · exact lpChunk2_14_12
  · exact lpChunk2_14_13
  · exact lpChunk2_14_14
  · exact lpChunk2_14_15
  · exact lpChunk2_14_16
  · exact lpChunk2_14_17
  · exact lpChunk2_14_18
  · exact lpChunk2_14_19
  · exact lpChunk2_14_20
  · exact lpChunk2_14_21
  · exact lpChunk2_14_22
  · exact lpChunk2_14_23
  · exact lpChunk2_14_24
  · exact lpChunk2_14_25
  · exact lpChunk2_14_26
  · exact lpChunk2_14_27
  · exact lpChunk2_14_28
  · exact lpChunk2_14_29
  · exact lpChunk2_14_30
  · exact lpChunk2_14_31
  · exact lpChunk2_14_32
  · exact lpChunk2_14_33
  · exact lpChunk2_14_34
  · exact lpChunk2_14_35
  · exact lpChunk2_14_36
  · exact lpChunk2_14_37
  · exact lpChunk2_14_38
  · exact lpChunk2_14_39
  · exact lpChunk2_14_40
  · exact lpChunk2_14_41
  · exact lpChunk2_14_42
  · exact lpChunk2_14_43
  · exact lpChunk2_14_44
  · exact lpChunk2_14_45
  · exact lpChunk2_14_46
  · exact lpChunk2_14_47
  · exact lpChunk2_14_48
  · exact lpChunk2_14_49
  · exact lpChunk2_14_50
  · exact lpChunk2_14_51
  · exact lpChunk2_14_52
  · exact lpChunk2_14_53
  · exact lpChunk2_14_54
  · exact lpChunk2_14_55
  · exact lpChunk2_14_56
  · exact lpChunk2_14_57
  · exact lpChunk2_14_58
  · exact lpChunk2_14_59
  · exact lpChunk2_14_60
  · exact lpChunk2_14_61
  · exact lpChunk2_14_62
  · exact lpChunk2_14_63
def lpNode2_14 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_14 := .leaf lpCombo2_14
  (lpPass_from_cached_chunks tenOrbitShape2 (shapeKnown 10 tenOrbitShape2) lpAssume2_14 lpCombo2_14 tenOrbitSlotMask2 tenOrbitSlotMask2_checked (fun j => lpChunkClaim2_14[j]!)
    (by decide +kernel) lpAll2_14 (by decide +kernel))

#print axioms lpNode2_14

end UnionClosedBoundary.FiniteMask
