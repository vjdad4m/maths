import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitCert2Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_15 : List ℤ := [-7, -2, -45, -19, -15, -1, -64, -20, -14, -2, -62, -18, -21, -2, -63, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, 0, -45, -5, -8, 0, -26, -6, -14, 0, -34, -3, -8, 0, -15, -2]
private theorem lpChunk2_15_0 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 0 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_15_1 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_15_2 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 2 = (-45:ℤ) := by decide +kernel
private theorem lpChunk2_15_3 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 3 = (-19:ℤ) := by decide +kernel
private theorem lpChunk2_15_4 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 4 = (-15:ℤ) := by decide +kernel
private theorem lpChunk2_15_5 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 5 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_15_6 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 6 = (-64:ℤ) := by decide +kernel
private theorem lpChunk2_15_7 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 7 = (-20:ℤ) := by decide +kernel
private theorem lpChunk2_15_8 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 8 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_15_9 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_15_10 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 10 = (-62:ℤ) := by decide +kernel
private theorem lpChunk2_15_11 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 11 = (-18:ℤ) := by decide +kernel
private theorem lpChunk2_15_12 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 12 = (-21:ℤ) := by decide +kernel
private theorem lpChunk2_15_13 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 13 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_15_14 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 14 = (-63:ℤ) := by decide +kernel
private theorem lpChunk2_15_15 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 15 = (-11:ℤ) := by decide +kernel
private theorem lpChunk2_15_16 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_17 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_18 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_19 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_20 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_21 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_22 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_23 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_24 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_25 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_26 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_27 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_28 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_29 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_30 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_31 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_32 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_33 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_34 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_35 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_36 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_37 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_38 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_39 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_40 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_41 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_42 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_43 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_44 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_45 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_46 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_47 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_48 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 48 = (-16:ℤ) := by decide +kernel
private theorem lpChunk2_15_49 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_50 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 50 = (-45:ℤ) := by decide +kernel
private theorem lpChunk2_15_51 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 51 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_15_52 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 52 = (-8:ℤ) := by decide +kernel
private theorem lpChunk2_15_53 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_54 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 54 = (-26:ℤ) := by decide +kernel
private theorem lpChunk2_15_55 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 55 = (-6:ℤ) := by decide +kernel
private theorem lpChunk2_15_56 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 56 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_15_57 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_58 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 58 = (-34:ℤ) := by decide +kernel
private theorem lpChunk2_15_59 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 59 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_15_60 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk2_15_61 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_62 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 62 = (-15:ℤ) := by decide +kernel
private theorem lpChunk2_15_63 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 63 = (-2:ℤ) := by decide +kernel
private theorem lpAll2_15 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_15 j.val = lpChunkClaim2_15[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_15_0
  · exact lpChunk2_15_1
  · exact lpChunk2_15_2
  · exact lpChunk2_15_3
  · exact lpChunk2_15_4
  · exact lpChunk2_15_5
  · exact lpChunk2_15_6
  · exact lpChunk2_15_7
  · exact lpChunk2_15_8
  · exact lpChunk2_15_9
  · exact lpChunk2_15_10
  · exact lpChunk2_15_11
  · exact lpChunk2_15_12
  · exact lpChunk2_15_13
  · exact lpChunk2_15_14
  · exact lpChunk2_15_15
  · exact lpChunk2_15_16
  · exact lpChunk2_15_17
  · exact lpChunk2_15_18
  · exact lpChunk2_15_19
  · exact lpChunk2_15_20
  · exact lpChunk2_15_21
  · exact lpChunk2_15_22
  · exact lpChunk2_15_23
  · exact lpChunk2_15_24
  · exact lpChunk2_15_25
  · exact lpChunk2_15_26
  · exact lpChunk2_15_27
  · exact lpChunk2_15_28
  · exact lpChunk2_15_29
  · exact lpChunk2_15_30
  · exact lpChunk2_15_31
  · exact lpChunk2_15_32
  · exact lpChunk2_15_33
  · exact lpChunk2_15_34
  · exact lpChunk2_15_35
  · exact lpChunk2_15_36
  · exact lpChunk2_15_37
  · exact lpChunk2_15_38
  · exact lpChunk2_15_39
  · exact lpChunk2_15_40
  · exact lpChunk2_15_41
  · exact lpChunk2_15_42
  · exact lpChunk2_15_43
  · exact lpChunk2_15_44
  · exact lpChunk2_15_45
  · exact lpChunk2_15_46
  · exact lpChunk2_15_47
  · exact lpChunk2_15_48
  · exact lpChunk2_15_49
  · exact lpChunk2_15_50
  · exact lpChunk2_15_51
  · exact lpChunk2_15_52
  · exact lpChunk2_15_53
  · exact lpChunk2_15_54
  · exact lpChunk2_15_55
  · exact lpChunk2_15_56
  · exact lpChunk2_15_57
  · exact lpChunk2_15_58
  · exact lpChunk2_15_59
  · exact lpChunk2_15_60
  · exact lpChunk2_15_61
  · exact lpChunk2_15_62
  · exact lpChunk2_15_63
def lpNode2_15 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_15 := .leaf lpCombo2_15
  (lpPass_from_cached_chunks tenOrbitShape2 (shapeKnown 10 tenOrbitShape2) lpAssume2_15 lpCombo2_15 tenOrbitSlotMask2 tenOrbitSlotMask2_checked (fun j => lpChunkClaim2_15[j]!)
    (by decide +kernel) lpAll2_15 (by decide +kernel))

#print axioms lpNode2_15

end UnionClosedBoundary.FiniteMask
