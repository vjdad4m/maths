import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_14 : List ℤ := [-1, -2, 0, 0, -15, -23, 0, 0, -4, -12, 0, 0, -31, -41, 0, 0, -4, -14, 0, 0, -51, -54, 0, 0, -29, -30, 0, 0, -72, -48, 0, 0, 0, 0, 0, 0, -8, -10, 0, 0, -5, -4, 0, 0, -15, -17, 0, 0, -5, -7, 0, 0, -28, -23, 0, 0, -13, -12, 0, 0, -32, -25, -14, -23]
private theorem lpChunk17_14_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_14_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_14_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 4 = (-15:ℤ) := by decide +kernel
private theorem lpChunk17_14_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 5 = (-23:ℤ) := by decide +kernel
private theorem lpChunk17_14_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 8 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_14_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 9 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_14_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 12 = (-31:ℤ) := by decide +kernel
private theorem lpChunk17_14_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 13 = (-41:ℤ) := by decide +kernel
private theorem lpChunk17_14_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 16 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_14_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 17 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_14_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 20 = (-51:ℤ) := by decide +kernel
private theorem lpChunk17_14_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 21 = (-54:ℤ) := by decide +kernel
private theorem lpChunk17_14_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 24 = (-29:ℤ) := by decide +kernel
private theorem lpChunk17_14_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 25 = (-30:ℤ) := by decide +kernel
private theorem lpChunk17_14_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 28 = (-72:ℤ) := by decide +kernel
private theorem lpChunk17_14_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 29 = (-48:ℤ) := by decide +kernel
private theorem lpChunk17_14_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 36 = (-8:ℤ) := by decide +kernel
private theorem lpChunk17_14_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 37 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_14_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 40 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_14_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 41 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_14_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 44 = (-15:ℤ) := by decide +kernel
private theorem lpChunk17_14_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 45 = (-17:ℤ) := by decide +kernel
private theorem lpChunk17_14_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 48 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_14_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 49 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_14_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 52 = (-28:ℤ) := by decide +kernel
private theorem lpChunk17_14_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 53 = (-23:ℤ) := by decide +kernel
private theorem lpChunk17_14_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 56 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_14_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 57 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_14_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_14_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 60 = (-32:ℤ) := by decide +kernel
private theorem lpChunk17_14_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 61 = (-25:ℤ) := by decide +kernel
private theorem lpChunk17_14_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 62 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_14_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 63 = (-23:ℤ) := by decide +kernel
private theorem lpAll17_14 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_14 j.val = lpChunkClaim17_14[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_14_0
  · exact lpChunk17_14_1
  · exact lpChunk17_14_2
  · exact lpChunk17_14_3
  · exact lpChunk17_14_4
  · exact lpChunk17_14_5
  · exact lpChunk17_14_6
  · exact lpChunk17_14_7
  · exact lpChunk17_14_8
  · exact lpChunk17_14_9
  · exact lpChunk17_14_10
  · exact lpChunk17_14_11
  · exact lpChunk17_14_12
  · exact lpChunk17_14_13
  · exact lpChunk17_14_14
  · exact lpChunk17_14_15
  · exact lpChunk17_14_16
  · exact lpChunk17_14_17
  · exact lpChunk17_14_18
  · exact lpChunk17_14_19
  · exact lpChunk17_14_20
  · exact lpChunk17_14_21
  · exact lpChunk17_14_22
  · exact lpChunk17_14_23
  · exact lpChunk17_14_24
  · exact lpChunk17_14_25
  · exact lpChunk17_14_26
  · exact lpChunk17_14_27
  · exact lpChunk17_14_28
  · exact lpChunk17_14_29
  · exact lpChunk17_14_30
  · exact lpChunk17_14_31
  · exact lpChunk17_14_32
  · exact lpChunk17_14_33
  · exact lpChunk17_14_34
  · exact lpChunk17_14_35
  · exact lpChunk17_14_36
  · exact lpChunk17_14_37
  · exact lpChunk17_14_38
  · exact lpChunk17_14_39
  · exact lpChunk17_14_40
  · exact lpChunk17_14_41
  · exact lpChunk17_14_42
  · exact lpChunk17_14_43
  · exact lpChunk17_14_44
  · exact lpChunk17_14_45
  · exact lpChunk17_14_46
  · exact lpChunk17_14_47
  · exact lpChunk17_14_48
  · exact lpChunk17_14_49
  · exact lpChunk17_14_50
  · exact lpChunk17_14_51
  · exact lpChunk17_14_52
  · exact lpChunk17_14_53
  · exact lpChunk17_14_54
  · exact lpChunk17_14_55
  · exact lpChunk17_14_56
  · exact lpChunk17_14_57
  · exact lpChunk17_14_58
  · exact lpChunk17_14_59
  · exact lpChunk17_14_60
  · exact lpChunk17_14_61
  · exact lpChunk17_14_62
  · exact lpChunk17_14_63
def lpNode17_14 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_14 := .leaf lpCombo17_14
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_14 lpCombo17_14 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_14[j]!)
    (by decide +kernel) lpAll17_14 (by decide +kernel))

#print axioms lpNode17_14

end UnionClosedBoundary.FiniteMask
