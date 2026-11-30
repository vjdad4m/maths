import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_30 : List ℤ := [-7, 0, 0, 0, -10, 0, 0, 0, -37, -4, 0, 0, -45, -4, 0, 0, -6, 0, 0, 0, -3, 0, 0, 0, -32, -1, 0, 0, -27, 0, 0, 0, -24, -1, 0, 0, -28, -1, 0, 0, -70, -18, 0, 0, -74, -14, 0, 0, -20, 0, 0, 0, -13, 0, 0, 0, -51, -9, 0, 0, -49, -1, -12, -3]
private theorem lpChunk17_30_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 0 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_30_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 4 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_30_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 8 = (-37:ℤ) := by decide +kernel
private theorem lpChunk17_30_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 9 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_30_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 12 = (-45:ℤ) := by decide +kernel
private theorem lpChunk17_30_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 13 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_30_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 16 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_30_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 20 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_30_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 24 = (-32:ℤ) := by decide +kernel
private theorem lpChunk17_30_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 25 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_30_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 28 = (-27:ℤ) := by decide +kernel
private theorem lpChunk17_30_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 32 = (-24:ℤ) := by decide +kernel
private theorem lpChunk17_30_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 33 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_30_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 36 = (-28:ℤ) := by decide +kernel
private theorem lpChunk17_30_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 37 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_30_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 40 = (-70:ℤ) := by decide +kernel
private theorem lpChunk17_30_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 41 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_30_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 44 = (-74:ℤ) := by decide +kernel
private theorem lpChunk17_30_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 45 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_30_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 48 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_30_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 52 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_30_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 56 = (-51:ℤ) := by decide +kernel
private theorem lpChunk17_30_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 57 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_30_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_30_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 60 = (-49:ℤ) := by decide +kernel
private theorem lpChunk17_30_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 61 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_30_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 62 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_30_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 63 = (-3:ℤ) := by decide +kernel
private theorem lpAll17_30 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_30 j.val = lpChunkClaim17_30[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_30_0
  · exact lpChunk17_30_1
  · exact lpChunk17_30_2
  · exact lpChunk17_30_3
  · exact lpChunk17_30_4
  · exact lpChunk17_30_5
  · exact lpChunk17_30_6
  · exact lpChunk17_30_7
  · exact lpChunk17_30_8
  · exact lpChunk17_30_9
  · exact lpChunk17_30_10
  · exact lpChunk17_30_11
  · exact lpChunk17_30_12
  · exact lpChunk17_30_13
  · exact lpChunk17_30_14
  · exact lpChunk17_30_15
  · exact lpChunk17_30_16
  · exact lpChunk17_30_17
  · exact lpChunk17_30_18
  · exact lpChunk17_30_19
  · exact lpChunk17_30_20
  · exact lpChunk17_30_21
  · exact lpChunk17_30_22
  · exact lpChunk17_30_23
  · exact lpChunk17_30_24
  · exact lpChunk17_30_25
  · exact lpChunk17_30_26
  · exact lpChunk17_30_27
  · exact lpChunk17_30_28
  · exact lpChunk17_30_29
  · exact lpChunk17_30_30
  · exact lpChunk17_30_31
  · exact lpChunk17_30_32
  · exact lpChunk17_30_33
  · exact lpChunk17_30_34
  · exact lpChunk17_30_35
  · exact lpChunk17_30_36
  · exact lpChunk17_30_37
  · exact lpChunk17_30_38
  · exact lpChunk17_30_39
  · exact lpChunk17_30_40
  · exact lpChunk17_30_41
  · exact lpChunk17_30_42
  · exact lpChunk17_30_43
  · exact lpChunk17_30_44
  · exact lpChunk17_30_45
  · exact lpChunk17_30_46
  · exact lpChunk17_30_47
  · exact lpChunk17_30_48
  · exact lpChunk17_30_49
  · exact lpChunk17_30_50
  · exact lpChunk17_30_51
  · exact lpChunk17_30_52
  · exact lpChunk17_30_53
  · exact lpChunk17_30_54
  · exact lpChunk17_30_55
  · exact lpChunk17_30_56
  · exact lpChunk17_30_57
  · exact lpChunk17_30_58
  · exact lpChunk17_30_59
  · exact lpChunk17_30_60
  · exact lpChunk17_30_61
  · exact lpChunk17_30_62
  · exact lpChunk17_30_63
def lpNode17_30 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_30 := .leaf lpCombo17_30
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_30 lpCombo17_30 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_30[j]!)
    (by decide +kernel) lpAll17_30 (by decide +kernel))

#print axioms lpNode17_30

end UnionClosedBoundary.FiniteMask
