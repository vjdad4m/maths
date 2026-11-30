import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_26 : List ℤ := [0, 0, 0, 0, -2, -2, 0, 0, -2, -3, 0, 0, -12, -17, 0, 0, 0, 0, 0, 0, -14, -18, 0, 0, -14, -13, 0, 0, -28, -25, 0, 0, -1, 0, 0, 0, -13, -13, 0, 0, -13, -12, 0, 0, -37, -38, 0, 0, -8, -9, 0, 0, -28, -24, 0, 0, -28, -27, 0, 0, -44, -31, -20, -41]
private theorem lpChunk17_26_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_26_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_26_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_26_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 9 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_26_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 12 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_26_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 13 = (-17:ℤ) := by decide +kernel
private theorem lpChunk17_26_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 20 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_26_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 21 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_26_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 24 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_26_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 25 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_26_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 28 = (-28:ℤ) := by decide +kernel
private theorem lpChunk17_26_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 29 = (-25:ℤ) := by decide +kernel
private theorem lpChunk17_26_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_26_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 36 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_26_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 37 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_26_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 40 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_26_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 41 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_26_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 44 = (-37:ℤ) := by decide +kernel
private theorem lpChunk17_26_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 45 = (-38:ℤ) := by decide +kernel
private theorem lpChunk17_26_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 48 = (-8:ℤ) := by decide +kernel
private theorem lpChunk17_26_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 49 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_26_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 52 = (-28:ℤ) := by decide +kernel
private theorem lpChunk17_26_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 53 = (-24:ℤ) := by decide +kernel
private theorem lpChunk17_26_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 56 = (-28:ℤ) := by decide +kernel
private theorem lpChunk17_26_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 57 = (-27:ℤ) := by decide +kernel
private theorem lpChunk17_26_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_26_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 60 = (-44:ℤ) := by decide +kernel
private theorem lpChunk17_26_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 61 = (-31:ℤ) := by decide +kernel
private theorem lpChunk17_26_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 62 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_26_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 63 = (-41:ℤ) := by decide +kernel
private theorem lpAll17_26 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_26 j.val = lpChunkClaim17_26[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_26_0
  · exact lpChunk17_26_1
  · exact lpChunk17_26_2
  · exact lpChunk17_26_3
  · exact lpChunk17_26_4
  · exact lpChunk17_26_5
  · exact lpChunk17_26_6
  · exact lpChunk17_26_7
  · exact lpChunk17_26_8
  · exact lpChunk17_26_9
  · exact lpChunk17_26_10
  · exact lpChunk17_26_11
  · exact lpChunk17_26_12
  · exact lpChunk17_26_13
  · exact lpChunk17_26_14
  · exact lpChunk17_26_15
  · exact lpChunk17_26_16
  · exact lpChunk17_26_17
  · exact lpChunk17_26_18
  · exact lpChunk17_26_19
  · exact lpChunk17_26_20
  · exact lpChunk17_26_21
  · exact lpChunk17_26_22
  · exact lpChunk17_26_23
  · exact lpChunk17_26_24
  · exact lpChunk17_26_25
  · exact lpChunk17_26_26
  · exact lpChunk17_26_27
  · exact lpChunk17_26_28
  · exact lpChunk17_26_29
  · exact lpChunk17_26_30
  · exact lpChunk17_26_31
  · exact lpChunk17_26_32
  · exact lpChunk17_26_33
  · exact lpChunk17_26_34
  · exact lpChunk17_26_35
  · exact lpChunk17_26_36
  · exact lpChunk17_26_37
  · exact lpChunk17_26_38
  · exact lpChunk17_26_39
  · exact lpChunk17_26_40
  · exact lpChunk17_26_41
  · exact lpChunk17_26_42
  · exact lpChunk17_26_43
  · exact lpChunk17_26_44
  · exact lpChunk17_26_45
  · exact lpChunk17_26_46
  · exact lpChunk17_26_47
  · exact lpChunk17_26_48
  · exact lpChunk17_26_49
  · exact lpChunk17_26_50
  · exact lpChunk17_26_51
  · exact lpChunk17_26_52
  · exact lpChunk17_26_53
  · exact lpChunk17_26_54
  · exact lpChunk17_26_55
  · exact lpChunk17_26_56
  · exact lpChunk17_26_57
  · exact lpChunk17_26_58
  · exact lpChunk17_26_59
  · exact lpChunk17_26_60
  · exact lpChunk17_26_61
  · exact lpChunk17_26_62
  · exact lpChunk17_26_63
def lpNode17_26 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_26 := .leaf lpCombo17_26
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_26 lpCombo17_26 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_26[j]!)
    (by decide +kernel) lpAll17_26 (by decide +kernel))

#print axioms lpNode17_26

end UnionClosedBoundary.FiniteMask
