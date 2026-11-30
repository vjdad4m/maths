import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitCert2Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_8 : List ℤ := [-1, -2, -2, 0, -5, 0, 0, -4, -3, 0, 0, -3, 0, -3, -2, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7, -4, -4, 0, -4, 0, 0, -6, -5, -5, 0, -5, 0, -6, -5, -17]
private theorem lpChunk2_8_0 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_8_1 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_8_2 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_8_3 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_4 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 4 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_8_5 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_6 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_7 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 7 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_8_8 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 8 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_8_9 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_10 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_11 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 11 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_8_12 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_13 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 13 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_8_14 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_8_15 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 15 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_8_16 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_17 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_18 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_19 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_20 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_21 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_22 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_23 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_24 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_25 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_26 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_27 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_28 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_29 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_30 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_31 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_32 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_33 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_34 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_35 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_36 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_37 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_38 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_39 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_40 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_41 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_42 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_43 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_44 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_45 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_46 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_47 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_48 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 48 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_8_49 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 49 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_8_50 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 50 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_8_51 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_52 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 52 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_8_53 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_54 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_55 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 55 = (-6:ℤ) := by decide +kernel
private theorem lpChunk2_8_56 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 56 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_8_57 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 57 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_8_58 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_59 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_8_60 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_61 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 61 = (-6:ℤ) := by decide +kernel
private theorem lpChunk2_8_62 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 62 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_8_63 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 63 = (-17:ℤ) := by decide +kernel
private theorem lpAll2_8 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_8 j.val = lpChunkClaim2_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_8_0
  · exact lpChunk2_8_1
  · exact lpChunk2_8_2
  · exact lpChunk2_8_3
  · exact lpChunk2_8_4
  · exact lpChunk2_8_5
  · exact lpChunk2_8_6
  · exact lpChunk2_8_7
  · exact lpChunk2_8_8
  · exact lpChunk2_8_9
  · exact lpChunk2_8_10
  · exact lpChunk2_8_11
  · exact lpChunk2_8_12
  · exact lpChunk2_8_13
  · exact lpChunk2_8_14
  · exact lpChunk2_8_15
  · exact lpChunk2_8_16
  · exact lpChunk2_8_17
  · exact lpChunk2_8_18
  · exact lpChunk2_8_19
  · exact lpChunk2_8_20
  · exact lpChunk2_8_21
  · exact lpChunk2_8_22
  · exact lpChunk2_8_23
  · exact lpChunk2_8_24
  · exact lpChunk2_8_25
  · exact lpChunk2_8_26
  · exact lpChunk2_8_27
  · exact lpChunk2_8_28
  · exact lpChunk2_8_29
  · exact lpChunk2_8_30
  · exact lpChunk2_8_31
  · exact lpChunk2_8_32
  · exact lpChunk2_8_33
  · exact lpChunk2_8_34
  · exact lpChunk2_8_35
  · exact lpChunk2_8_36
  · exact lpChunk2_8_37
  · exact lpChunk2_8_38
  · exact lpChunk2_8_39
  · exact lpChunk2_8_40
  · exact lpChunk2_8_41
  · exact lpChunk2_8_42
  · exact lpChunk2_8_43
  · exact lpChunk2_8_44
  · exact lpChunk2_8_45
  · exact lpChunk2_8_46
  · exact lpChunk2_8_47
  · exact lpChunk2_8_48
  · exact lpChunk2_8_49
  · exact lpChunk2_8_50
  · exact lpChunk2_8_51
  · exact lpChunk2_8_52
  · exact lpChunk2_8_53
  · exact lpChunk2_8_54
  · exact lpChunk2_8_55
  · exact lpChunk2_8_56
  · exact lpChunk2_8_57
  · exact lpChunk2_8_58
  · exact lpChunk2_8_59
  · exact lpChunk2_8_60
  · exact lpChunk2_8_61
  · exact lpChunk2_8_62
  · exact lpChunk2_8_63
def lpNode2_8 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_8 := .leaf lpCombo2_8
  (lpPass_from_cached_chunks tenOrbitShape2 (shapeKnown 10 tenOrbitShape2) lpAssume2_8 lpCombo2_8 tenOrbitSlotMask2 tenOrbitSlotMask2_checked (fun j => lpChunkClaim2_8[j]!)
    (by decide +kernel) lpAll2_8 (by decide +kernel))

#print axioms lpNode2_8

end UnionClosedBoundary.FiniteMask
