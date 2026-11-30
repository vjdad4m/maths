import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitCert2Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_16 : List ℤ := [-1, -4, -6, -10, 0, 0, 0, 0, -8, -14, -24, -33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -32, -28, -50, -42, 0, 0, -2, -2, -63, -53, -83, -84, -5, -3, -18, -10]
private theorem lpChunk2_16_0 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_16_1 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 1 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_16_2 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 2 = (-6:ℤ) := by decide +kernel
private theorem lpChunk2_16_3 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 3 = (-10:ℤ) := by decide +kernel
private theorem lpChunk2_16_4 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_5 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_6 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_7 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_8 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 8 = (-8:ℤ) := by decide +kernel
private theorem lpChunk2_16_9 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 9 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_16_10 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 10 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_16_11 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 11 = (-33:ℤ) := by decide +kernel
private theorem lpChunk2_16_12 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_13 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_14 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_15 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_16 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_17 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_18 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_19 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_20 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_21 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_22 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_23 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_24 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_25 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_26 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_27 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_28 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_29 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_30 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_31 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_32 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_33 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_34 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_35 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_36 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_37 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_38 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_39 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_40 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_41 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_42 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_43 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_44 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_45 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_46 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_47 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_48 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 48 = (-32:ℤ) := by decide +kernel
private theorem lpChunk2_16_49 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 49 = (-28:ℤ) := by decide +kernel
private theorem lpChunk2_16_50 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 50 = (-50:ℤ) := by decide +kernel
private theorem lpChunk2_16_51 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 51 = (-42:ℤ) := by decide +kernel
private theorem lpChunk2_16_52 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_53 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_16_54 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 54 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_16_55 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 55 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_16_56 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 56 = (-63:ℤ) := by decide +kernel
private theorem lpChunk2_16_57 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 57 = (-53:ℤ) := by decide +kernel
private theorem lpChunk2_16_58 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 58 = (-83:ℤ) := by decide +kernel
private theorem lpChunk2_16_59 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 59 = (-84:ℤ) := by decide +kernel
private theorem lpChunk2_16_60 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 60 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_16_61 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 61 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_16_62 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 62 = (-18:ℤ) := by decide +kernel
private theorem lpChunk2_16_63 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 63 = (-10:ℤ) := by decide +kernel
private theorem lpAll2_16 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_16 j.val = lpChunkClaim2_16[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_16_0
  · exact lpChunk2_16_1
  · exact lpChunk2_16_2
  · exact lpChunk2_16_3
  · exact lpChunk2_16_4
  · exact lpChunk2_16_5
  · exact lpChunk2_16_6
  · exact lpChunk2_16_7
  · exact lpChunk2_16_8
  · exact lpChunk2_16_9
  · exact lpChunk2_16_10
  · exact lpChunk2_16_11
  · exact lpChunk2_16_12
  · exact lpChunk2_16_13
  · exact lpChunk2_16_14
  · exact lpChunk2_16_15
  · exact lpChunk2_16_16
  · exact lpChunk2_16_17
  · exact lpChunk2_16_18
  · exact lpChunk2_16_19
  · exact lpChunk2_16_20
  · exact lpChunk2_16_21
  · exact lpChunk2_16_22
  · exact lpChunk2_16_23
  · exact lpChunk2_16_24
  · exact lpChunk2_16_25
  · exact lpChunk2_16_26
  · exact lpChunk2_16_27
  · exact lpChunk2_16_28
  · exact lpChunk2_16_29
  · exact lpChunk2_16_30
  · exact lpChunk2_16_31
  · exact lpChunk2_16_32
  · exact lpChunk2_16_33
  · exact lpChunk2_16_34
  · exact lpChunk2_16_35
  · exact lpChunk2_16_36
  · exact lpChunk2_16_37
  · exact lpChunk2_16_38
  · exact lpChunk2_16_39
  · exact lpChunk2_16_40
  · exact lpChunk2_16_41
  · exact lpChunk2_16_42
  · exact lpChunk2_16_43
  · exact lpChunk2_16_44
  · exact lpChunk2_16_45
  · exact lpChunk2_16_46
  · exact lpChunk2_16_47
  · exact lpChunk2_16_48
  · exact lpChunk2_16_49
  · exact lpChunk2_16_50
  · exact lpChunk2_16_51
  · exact lpChunk2_16_52
  · exact lpChunk2_16_53
  · exact lpChunk2_16_54
  · exact lpChunk2_16_55
  · exact lpChunk2_16_56
  · exact lpChunk2_16_57
  · exact lpChunk2_16_58
  · exact lpChunk2_16_59
  · exact lpChunk2_16_60
  · exact lpChunk2_16_61
  · exact lpChunk2_16_62
  · exact lpChunk2_16_63
def lpNode2_16 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_16 := .leaf lpCombo2_16
  (lpPass_from_cached_chunks tenOrbitShape2 (shapeKnown 10 tenOrbitShape2) lpAssume2_16 lpCombo2_16 tenOrbitSlotMask2 tenOrbitSlotMask2_checked (fun j => lpChunkClaim2_16[j]!)
    (by decide +kernel) lpAll2_16 (by decide +kernel))

#print axioms lpNode2_16

end UnionClosedBoundary.FiniteMask
