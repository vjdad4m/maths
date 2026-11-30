import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitCert2Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_4 : List ℤ := [0, -1, 0, -4, -1, -4, -4, -17, -1, -4, -4, -11, -4, -16, -14, -28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -7, -7, -9, -7, -9, -5, -24, -7, -5, -7, -25, -8, -24, -24, -106]
private theorem lpChunk2_4_0 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_1 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 1 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_4_2 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_3 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 3 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_4_4 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 4 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_4_5 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 5 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_4_6 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 6 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_4_7 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 7 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_4_8 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_4_9 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 9 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_4_10 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 10 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_4_11 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 11 = (-11:ℤ) := by decide +kernel
private theorem lpChunk2_4_12 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 12 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_4_13 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 13 = (-16:ℤ) := by decide +kernel
private theorem lpChunk2_4_14 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 14 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_4_15 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 15 = (-28:ℤ) := by decide +kernel
private theorem lpChunk2_4_16 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_17 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_18 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_19 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_20 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_21 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_22 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_23 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_24 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_25 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_26 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_27 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_28 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_29 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_30 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_31 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_32 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_33 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_34 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_35 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_36 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_37 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_38 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_39 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_40 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_41 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_42 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_43 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_44 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_45 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_46 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_47 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_4_48 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 48 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_4_49 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 49 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_4_50 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 50 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_4_51 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 51 = (-9:ℤ) := by decide +kernel
private theorem lpChunk2_4_52 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 52 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_4_53 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 53 = (-9:ℤ) := by decide +kernel
private theorem lpChunk2_4_54 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 54 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_4_55 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 55 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_4_56 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 56 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_4_57 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 57 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_4_58 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 58 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_4_59 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 59 = (-25:ℤ) := by decide +kernel
private theorem lpChunk2_4_60 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk2_4_61 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 61 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_4_62 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 62 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_4_63 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 63 = (-106:ℤ) := by decide +kernel
private theorem lpAll2_4 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_4 j.val = lpChunkClaim2_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_4_0
  · exact lpChunk2_4_1
  · exact lpChunk2_4_2
  · exact lpChunk2_4_3
  · exact lpChunk2_4_4
  · exact lpChunk2_4_5
  · exact lpChunk2_4_6
  · exact lpChunk2_4_7
  · exact lpChunk2_4_8
  · exact lpChunk2_4_9
  · exact lpChunk2_4_10
  · exact lpChunk2_4_11
  · exact lpChunk2_4_12
  · exact lpChunk2_4_13
  · exact lpChunk2_4_14
  · exact lpChunk2_4_15
  · exact lpChunk2_4_16
  · exact lpChunk2_4_17
  · exact lpChunk2_4_18
  · exact lpChunk2_4_19
  · exact lpChunk2_4_20
  · exact lpChunk2_4_21
  · exact lpChunk2_4_22
  · exact lpChunk2_4_23
  · exact lpChunk2_4_24
  · exact lpChunk2_4_25
  · exact lpChunk2_4_26
  · exact lpChunk2_4_27
  · exact lpChunk2_4_28
  · exact lpChunk2_4_29
  · exact lpChunk2_4_30
  · exact lpChunk2_4_31
  · exact lpChunk2_4_32
  · exact lpChunk2_4_33
  · exact lpChunk2_4_34
  · exact lpChunk2_4_35
  · exact lpChunk2_4_36
  · exact lpChunk2_4_37
  · exact lpChunk2_4_38
  · exact lpChunk2_4_39
  · exact lpChunk2_4_40
  · exact lpChunk2_4_41
  · exact lpChunk2_4_42
  · exact lpChunk2_4_43
  · exact lpChunk2_4_44
  · exact lpChunk2_4_45
  · exact lpChunk2_4_46
  · exact lpChunk2_4_47
  · exact lpChunk2_4_48
  · exact lpChunk2_4_49
  · exact lpChunk2_4_50
  · exact lpChunk2_4_51
  · exact lpChunk2_4_52
  · exact lpChunk2_4_53
  · exact lpChunk2_4_54
  · exact lpChunk2_4_55
  · exact lpChunk2_4_56
  · exact lpChunk2_4_57
  · exact lpChunk2_4_58
  · exact lpChunk2_4_59
  · exact lpChunk2_4_60
  · exact lpChunk2_4_61
  · exact lpChunk2_4_62
  · exact lpChunk2_4_63
def lpNode2_4 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_4 := .leaf lpCombo2_4
  (lpPass_from_cached_chunks tenOrbitShape2 (shapeKnown 10 tenOrbitShape2) lpAssume2_4 lpCombo2_4 tenOrbitSlotMask2 tenOrbitSlotMask2_checked (fun j => lpChunkClaim2_4[j]!)
    (by decide +kernel) lpAll2_4 (by decide +kernel))

#print axioms lpNode2_4

end UnionClosedBoundary.FiniteMask
