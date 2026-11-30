import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_32 : List ℤ := [-7, -21, 0, 0, -16, -33, 0, 0, -3, -14, 0, 0, -10, -13, 0, 0, -5, -11, 0, 0, -8, -21, 0, 0, -1, -3, 0, 0, 0, -3, 0, 0, -20, -38, 0, 0, -28, -43, 0, 0, -12, -23, 0, 0, -15, -31, 0, 0, -13, -20, 0, 0, -19, -20, 0, 0, -3, -9, 0, 0, -4, -12, 0, -8]
private theorem lpChunk17_32_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 0 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_32_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 1 = (-21:ℤ) := by decide +kernel
private theorem lpChunk17_32_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 4 = (-16:ℤ) := by decide +kernel
private theorem lpChunk17_32_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 5 = (-33:ℤ) := by decide +kernel
private theorem lpChunk17_32_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 8 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_32_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 9 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_32_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 12 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_32_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 13 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_32_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 16 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_32_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 17 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_32_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 20 = (-8:ℤ) := by decide +kernel
private theorem lpChunk17_32_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 21 = (-21:ℤ) := by decide +kernel
private theorem lpChunk17_32_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 24 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_32_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_32_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 29 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_32_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 32 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_32_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 33 = (-38:ℤ) := by decide +kernel
private theorem lpChunk17_32_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 36 = (-28:ℤ) := by decide +kernel
private theorem lpChunk17_32_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 37 = (-43:ℤ) := by decide +kernel
private theorem lpChunk17_32_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 40 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_32_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 41 = (-23:ℤ) := by decide +kernel
private theorem lpChunk17_32_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 44 = (-15:ℤ) := by decide +kernel
private theorem lpChunk17_32_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 45 = (-31:ℤ) := by decide +kernel
private theorem lpChunk17_32_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 48 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_32_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 49 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_32_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 52 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_32_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 53 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_32_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_32_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 57 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_32_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 60 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_32_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 61 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_32_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_32_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 63 = (-8:ℤ) := by decide +kernel
private theorem lpAll17_32 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_32 j.val = lpChunkClaim17_32[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_32_0
  · exact lpChunk17_32_1
  · exact lpChunk17_32_2
  · exact lpChunk17_32_3
  · exact lpChunk17_32_4
  · exact lpChunk17_32_5
  · exact lpChunk17_32_6
  · exact lpChunk17_32_7
  · exact lpChunk17_32_8
  · exact lpChunk17_32_9
  · exact lpChunk17_32_10
  · exact lpChunk17_32_11
  · exact lpChunk17_32_12
  · exact lpChunk17_32_13
  · exact lpChunk17_32_14
  · exact lpChunk17_32_15
  · exact lpChunk17_32_16
  · exact lpChunk17_32_17
  · exact lpChunk17_32_18
  · exact lpChunk17_32_19
  · exact lpChunk17_32_20
  · exact lpChunk17_32_21
  · exact lpChunk17_32_22
  · exact lpChunk17_32_23
  · exact lpChunk17_32_24
  · exact lpChunk17_32_25
  · exact lpChunk17_32_26
  · exact lpChunk17_32_27
  · exact lpChunk17_32_28
  · exact lpChunk17_32_29
  · exact lpChunk17_32_30
  · exact lpChunk17_32_31
  · exact lpChunk17_32_32
  · exact lpChunk17_32_33
  · exact lpChunk17_32_34
  · exact lpChunk17_32_35
  · exact lpChunk17_32_36
  · exact lpChunk17_32_37
  · exact lpChunk17_32_38
  · exact lpChunk17_32_39
  · exact lpChunk17_32_40
  · exact lpChunk17_32_41
  · exact lpChunk17_32_42
  · exact lpChunk17_32_43
  · exact lpChunk17_32_44
  · exact lpChunk17_32_45
  · exact lpChunk17_32_46
  · exact lpChunk17_32_47
  · exact lpChunk17_32_48
  · exact lpChunk17_32_49
  · exact lpChunk17_32_50
  · exact lpChunk17_32_51
  · exact lpChunk17_32_52
  · exact lpChunk17_32_53
  · exact lpChunk17_32_54
  · exact lpChunk17_32_55
  · exact lpChunk17_32_56
  · exact lpChunk17_32_57
  · exact lpChunk17_32_58
  · exact lpChunk17_32_59
  · exact lpChunk17_32_60
  · exact lpChunk17_32_61
  · exact lpChunk17_32_62
  · exact lpChunk17_32_63
def lpNode17_32 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_32 := .leaf lpCombo17_32
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_32 lpCombo17_32 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_32[j]!)
    (by decide +kernel) lpAll17_32 (by decide +kernel))

#print axioms lpNode17_32

end UnionClosedBoundary.FiniteMask
