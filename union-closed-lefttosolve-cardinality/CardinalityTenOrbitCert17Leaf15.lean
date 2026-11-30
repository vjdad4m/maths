import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_15 : List ℤ := [-1, 0, 0, 0, -3, -1, 0, 0, -18, -10, 0, 0, -42, -33, 0, 0, -12, -2, 0, 0, -54, -20, 0, 0, -37, -18, 0, 0, -113, -70, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -10, -1, 0, 0, -32, -17, 0, 0, -7, 0, 0, 0, -18, -2, 0, 0, -21, -8, 0, 0, -62, -35, -23, -66]
private theorem lpChunk17_15_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_15_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 4 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_15_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 5 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_15_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 8 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_15_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 9 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_15_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 12 = (-42:ℤ) := by decide +kernel
private theorem lpChunk17_15_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 13 = (-33:ℤ) := by decide +kernel
private theorem lpChunk17_15_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 16 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_15_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 17 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_15_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 20 = (-54:ℤ) := by decide +kernel
private theorem lpChunk17_15_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 21 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_15_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 24 = (-37:ℤ) := by decide +kernel
private theorem lpChunk17_15_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 25 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_15_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 28 = (-113:ℤ) := by decide +kernel
private theorem lpChunk17_15_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 29 = (-70:ℤ) := by decide +kernel
private theorem lpChunk17_15_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_15_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 40 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_15_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 41 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_15_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 44 = (-32:ℤ) := by decide +kernel
private theorem lpChunk17_15_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 45 = (-17:ℤ) := by decide +kernel
private theorem lpChunk17_15_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 48 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_15_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 52 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_15_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_15_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 56 = (-21:ℤ) := by decide +kernel
private theorem lpChunk17_15_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 57 = (-8:ℤ) := by decide +kernel
private theorem lpChunk17_15_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_15_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 60 = (-62:ℤ) := by decide +kernel
private theorem lpChunk17_15_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 61 = (-35:ℤ) := by decide +kernel
private theorem lpChunk17_15_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 62 = (-23:ℤ) := by decide +kernel
private theorem lpChunk17_15_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 63 = (-66:ℤ) := by decide +kernel
private theorem lpAll17_15 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_15 j.val = lpChunkClaim17_15[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_15_0
  · exact lpChunk17_15_1
  · exact lpChunk17_15_2
  · exact lpChunk17_15_3
  · exact lpChunk17_15_4
  · exact lpChunk17_15_5
  · exact lpChunk17_15_6
  · exact lpChunk17_15_7
  · exact lpChunk17_15_8
  · exact lpChunk17_15_9
  · exact lpChunk17_15_10
  · exact lpChunk17_15_11
  · exact lpChunk17_15_12
  · exact lpChunk17_15_13
  · exact lpChunk17_15_14
  · exact lpChunk17_15_15
  · exact lpChunk17_15_16
  · exact lpChunk17_15_17
  · exact lpChunk17_15_18
  · exact lpChunk17_15_19
  · exact lpChunk17_15_20
  · exact lpChunk17_15_21
  · exact lpChunk17_15_22
  · exact lpChunk17_15_23
  · exact lpChunk17_15_24
  · exact lpChunk17_15_25
  · exact lpChunk17_15_26
  · exact lpChunk17_15_27
  · exact lpChunk17_15_28
  · exact lpChunk17_15_29
  · exact lpChunk17_15_30
  · exact lpChunk17_15_31
  · exact lpChunk17_15_32
  · exact lpChunk17_15_33
  · exact lpChunk17_15_34
  · exact lpChunk17_15_35
  · exact lpChunk17_15_36
  · exact lpChunk17_15_37
  · exact lpChunk17_15_38
  · exact lpChunk17_15_39
  · exact lpChunk17_15_40
  · exact lpChunk17_15_41
  · exact lpChunk17_15_42
  · exact lpChunk17_15_43
  · exact lpChunk17_15_44
  · exact lpChunk17_15_45
  · exact lpChunk17_15_46
  · exact lpChunk17_15_47
  · exact lpChunk17_15_48
  · exact lpChunk17_15_49
  · exact lpChunk17_15_50
  · exact lpChunk17_15_51
  · exact lpChunk17_15_52
  · exact lpChunk17_15_53
  · exact lpChunk17_15_54
  · exact lpChunk17_15_55
  · exact lpChunk17_15_56
  · exact lpChunk17_15_57
  · exact lpChunk17_15_58
  · exact lpChunk17_15_59
  · exact lpChunk17_15_60
  · exact lpChunk17_15_61
  · exact lpChunk17_15_62
  · exact lpChunk17_15_63
def lpNode17_15 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_15 := .leaf lpCombo17_15
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_15 lpCombo17_15 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_15[j]!)
    (by decide +kernel) lpAll17_15 (by decide +kernel))

#print axioms lpNode17_15

end UnionClosedBoundary.FiniteMask
