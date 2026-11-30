import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_7 : List ℤ := [-11, -16, 0, 0, -9, -12, 0, 0, -11, -6, 0, 0, -14, -14, 0, 0, -16, -9, 0, 0, -13, -13, 0, 0, -10, -12, 0, 0, -11, -4, 0, 0, -11, -6, 0, 0, -13, -13, 0, 0, -10, -2, 0, 0, -11, -4, 0, 0, -10, -2, 0, 0, -11, -4, 0, 0, -12, -2, 0, 0, -14, -9, -5, -15]
private theorem lpChunk17_7_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 0 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_7_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 1 = (-16:ℤ) := by decide +kernel
private theorem lpChunk17_7_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_7_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 5 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_7_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 8 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_7_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 9 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_7_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 12 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_7_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 13 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_7_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 16 = (-16:ℤ) := by decide +kernel
private theorem lpChunk17_7_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 17 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_7_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 20 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_7_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 21 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_7_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 24 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_7_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 25 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_7_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 28 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_7_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 29 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_7_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 32 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_7_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 33 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_7_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 36 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_7_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 37 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_7_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 40 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_7_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_7_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 44 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_7_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 45 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_7_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 48 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_7_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_7_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 52 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_7_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 53 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_7_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 56 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_7_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 57 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_7_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_7_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 60 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_7_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 61 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_7_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 62 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_7_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 63 = (-15:ℤ) := by decide +kernel
private theorem lpAll17_7 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_7 j.val = lpChunkClaim17_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_7_0
  · exact lpChunk17_7_1
  · exact lpChunk17_7_2
  · exact lpChunk17_7_3
  · exact lpChunk17_7_4
  · exact lpChunk17_7_5
  · exact lpChunk17_7_6
  · exact lpChunk17_7_7
  · exact lpChunk17_7_8
  · exact lpChunk17_7_9
  · exact lpChunk17_7_10
  · exact lpChunk17_7_11
  · exact lpChunk17_7_12
  · exact lpChunk17_7_13
  · exact lpChunk17_7_14
  · exact lpChunk17_7_15
  · exact lpChunk17_7_16
  · exact lpChunk17_7_17
  · exact lpChunk17_7_18
  · exact lpChunk17_7_19
  · exact lpChunk17_7_20
  · exact lpChunk17_7_21
  · exact lpChunk17_7_22
  · exact lpChunk17_7_23
  · exact lpChunk17_7_24
  · exact lpChunk17_7_25
  · exact lpChunk17_7_26
  · exact lpChunk17_7_27
  · exact lpChunk17_7_28
  · exact lpChunk17_7_29
  · exact lpChunk17_7_30
  · exact lpChunk17_7_31
  · exact lpChunk17_7_32
  · exact lpChunk17_7_33
  · exact lpChunk17_7_34
  · exact lpChunk17_7_35
  · exact lpChunk17_7_36
  · exact lpChunk17_7_37
  · exact lpChunk17_7_38
  · exact lpChunk17_7_39
  · exact lpChunk17_7_40
  · exact lpChunk17_7_41
  · exact lpChunk17_7_42
  · exact lpChunk17_7_43
  · exact lpChunk17_7_44
  · exact lpChunk17_7_45
  · exact lpChunk17_7_46
  · exact lpChunk17_7_47
  · exact lpChunk17_7_48
  · exact lpChunk17_7_49
  · exact lpChunk17_7_50
  · exact lpChunk17_7_51
  · exact lpChunk17_7_52
  · exact lpChunk17_7_53
  · exact lpChunk17_7_54
  · exact lpChunk17_7_55
  · exact lpChunk17_7_56
  · exact lpChunk17_7_57
  · exact lpChunk17_7_58
  · exact lpChunk17_7_59
  · exact lpChunk17_7_60
  · exact lpChunk17_7_61
  · exact lpChunk17_7_62
  · exact lpChunk17_7_63
def lpNode17_7 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_7 := .leaf lpCombo17_7
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_7 lpCombo17_7 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_7[j]!)
    (by decide +kernel) lpAll17_7 (by decide +kernel))

#print axioms lpNode17_7

end UnionClosedBoundary.FiniteMask
