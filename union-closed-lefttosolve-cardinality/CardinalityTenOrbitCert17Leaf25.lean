import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_25 : List ℤ := [-12, -17, 0, 0, -13, -4, 0, 0, -50, -55, 0, 0, -31, -21, 0, 0, -17, -11, 0, 0, -4, 0, 0, 0, -36, -20, 0, 0, -7, 0, 0, 0, -17, -11, 0, 0, -4, 0, 0, 0, -36, -20, 0, 0, -7, 0, 0, 0, -14, -5, 0, 0, -1, 0, 0, 0, -19, -6, 0, 0, -15, -7, -2, -4]
private theorem lpChunk17_25_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 0 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_25_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 1 = (-17:ℤ) := by decide +kernel
private theorem lpChunk17_25_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 4 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_25_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 5 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_25_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 8 = (-50:ℤ) := by decide +kernel
private theorem lpChunk17_25_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 9 = (-55:ℤ) := by decide +kernel
private theorem lpChunk17_25_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 12 = (-31:ℤ) := by decide +kernel
private theorem lpChunk17_25_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 13 = (-21:ℤ) := by decide +kernel
private theorem lpChunk17_25_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 16 = (-17:ℤ) := by decide +kernel
private theorem lpChunk17_25_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 17 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_25_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 20 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_25_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 24 = (-36:ℤ) := by decide +kernel
private theorem lpChunk17_25_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 25 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_25_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 28 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_25_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 32 = (-17:ℤ) := by decide +kernel
private theorem lpChunk17_25_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 33 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_25_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 36 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_25_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 40 = (-36:ℤ) := by decide +kernel
private theorem lpChunk17_25_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 41 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_25_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 44 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_25_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 48 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_25_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 49 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_25_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_25_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 56 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_25_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 57 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_25_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_25_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 60 = (-15:ℤ) := by decide +kernel
private theorem lpChunk17_25_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 61 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_25_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_25_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 63 = (-4:ℤ) := by decide +kernel
private theorem lpAll17_25 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_25 j.val = lpChunkClaim17_25[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_25_0
  · exact lpChunk17_25_1
  · exact lpChunk17_25_2
  · exact lpChunk17_25_3
  · exact lpChunk17_25_4
  · exact lpChunk17_25_5
  · exact lpChunk17_25_6
  · exact lpChunk17_25_7
  · exact lpChunk17_25_8
  · exact lpChunk17_25_9
  · exact lpChunk17_25_10
  · exact lpChunk17_25_11
  · exact lpChunk17_25_12
  · exact lpChunk17_25_13
  · exact lpChunk17_25_14
  · exact lpChunk17_25_15
  · exact lpChunk17_25_16
  · exact lpChunk17_25_17
  · exact lpChunk17_25_18
  · exact lpChunk17_25_19
  · exact lpChunk17_25_20
  · exact lpChunk17_25_21
  · exact lpChunk17_25_22
  · exact lpChunk17_25_23
  · exact lpChunk17_25_24
  · exact lpChunk17_25_25
  · exact lpChunk17_25_26
  · exact lpChunk17_25_27
  · exact lpChunk17_25_28
  · exact lpChunk17_25_29
  · exact lpChunk17_25_30
  · exact lpChunk17_25_31
  · exact lpChunk17_25_32
  · exact lpChunk17_25_33
  · exact lpChunk17_25_34
  · exact lpChunk17_25_35
  · exact lpChunk17_25_36
  · exact lpChunk17_25_37
  · exact lpChunk17_25_38
  · exact lpChunk17_25_39
  · exact lpChunk17_25_40
  · exact lpChunk17_25_41
  · exact lpChunk17_25_42
  · exact lpChunk17_25_43
  · exact lpChunk17_25_44
  · exact lpChunk17_25_45
  · exact lpChunk17_25_46
  · exact lpChunk17_25_47
  · exact lpChunk17_25_48
  · exact lpChunk17_25_49
  · exact lpChunk17_25_50
  · exact lpChunk17_25_51
  · exact lpChunk17_25_52
  · exact lpChunk17_25_53
  · exact lpChunk17_25_54
  · exact lpChunk17_25_55
  · exact lpChunk17_25_56
  · exact lpChunk17_25_57
  · exact lpChunk17_25_58
  · exact lpChunk17_25_59
  · exact lpChunk17_25_60
  · exact lpChunk17_25_61
  · exact lpChunk17_25_62
  · exact lpChunk17_25_63
def lpNode17_25 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_25 := .leaf lpCombo17_25
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_25 lpCombo17_25 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_25[j]!)
    (by decide +kernel) lpAll17_25 (by decide +kernel))

#print axioms lpNode17_25

end UnionClosedBoundary.FiniteMask
