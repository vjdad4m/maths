import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_29 : List ℤ := [0, -2, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -9, 0, 0, 0, -6, 0, 0, 0, -9, 0, 0, 0, -4, 0, 0, -3, -31, 0, 0, -1, -17, 0, 0, -2, -19, 0, 0, 0, -18, 0, 0, -12, -47, 0, 0, -7, -34, 0, 0, -3, -24, 0, 0, -3, -26, -2, -31]
private theorem lpChunk17_29_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_29_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 5 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_29_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 9 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_29_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 13 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_29_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 17 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_29_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 21 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_29_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 25 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_29_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 29 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_29_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 32 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_29_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 33 = (-31:ℤ) := by decide +kernel
private theorem lpChunk17_29_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 36 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_29_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 37 = (-17:ℤ) := by decide +kernel
private theorem lpChunk17_29_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 40 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_29_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 41 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_29_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 45 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_29_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 48 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_29_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 49 = (-47:ℤ) := by decide +kernel
private theorem lpChunk17_29_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 52 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_29_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 53 = (-34:ℤ) := by decide +kernel
private theorem lpChunk17_29_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_29_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 57 = (-24:ℤ) := by decide +kernel
private theorem lpChunk17_29_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_29_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 60 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_29_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 61 = (-26:ℤ) := by decide +kernel
private theorem lpChunk17_29_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_29_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 63 = (-31:ℤ) := by decide +kernel
private theorem lpAll17_29 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_29 j.val = lpChunkClaim17_29[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_29_0
  · exact lpChunk17_29_1
  · exact lpChunk17_29_2
  · exact lpChunk17_29_3
  · exact lpChunk17_29_4
  · exact lpChunk17_29_5
  · exact lpChunk17_29_6
  · exact lpChunk17_29_7
  · exact lpChunk17_29_8
  · exact lpChunk17_29_9
  · exact lpChunk17_29_10
  · exact lpChunk17_29_11
  · exact lpChunk17_29_12
  · exact lpChunk17_29_13
  · exact lpChunk17_29_14
  · exact lpChunk17_29_15
  · exact lpChunk17_29_16
  · exact lpChunk17_29_17
  · exact lpChunk17_29_18
  · exact lpChunk17_29_19
  · exact lpChunk17_29_20
  · exact lpChunk17_29_21
  · exact lpChunk17_29_22
  · exact lpChunk17_29_23
  · exact lpChunk17_29_24
  · exact lpChunk17_29_25
  · exact lpChunk17_29_26
  · exact lpChunk17_29_27
  · exact lpChunk17_29_28
  · exact lpChunk17_29_29
  · exact lpChunk17_29_30
  · exact lpChunk17_29_31
  · exact lpChunk17_29_32
  · exact lpChunk17_29_33
  · exact lpChunk17_29_34
  · exact lpChunk17_29_35
  · exact lpChunk17_29_36
  · exact lpChunk17_29_37
  · exact lpChunk17_29_38
  · exact lpChunk17_29_39
  · exact lpChunk17_29_40
  · exact lpChunk17_29_41
  · exact lpChunk17_29_42
  · exact lpChunk17_29_43
  · exact lpChunk17_29_44
  · exact lpChunk17_29_45
  · exact lpChunk17_29_46
  · exact lpChunk17_29_47
  · exact lpChunk17_29_48
  · exact lpChunk17_29_49
  · exact lpChunk17_29_50
  · exact lpChunk17_29_51
  · exact lpChunk17_29_52
  · exact lpChunk17_29_53
  · exact lpChunk17_29_54
  · exact lpChunk17_29_55
  · exact lpChunk17_29_56
  · exact lpChunk17_29_57
  · exact lpChunk17_29_58
  · exact lpChunk17_29_59
  · exact lpChunk17_29_60
  · exact lpChunk17_29_61
  · exact lpChunk17_29_62
  · exact lpChunk17_29_63
def lpNode17_29 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_29 := .leaf lpCombo17_29
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_29 lpCombo17_29 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_29[j]!)
    (by decide +kernel) lpAll17_29 (by decide +kernel))

#print axioms lpNode17_29

end UnionClosedBoundary.FiniteMask
