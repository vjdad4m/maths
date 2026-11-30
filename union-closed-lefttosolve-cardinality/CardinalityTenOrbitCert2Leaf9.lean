import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitCert2Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_9 : List ℤ := [0, -1, 0, 0, 0, 0, -7, -32, 0, 0, -8, -31, -7, -30, -65, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, -4, -15, -23, 0, -4, -14, -24, -14, -23, -68, -108]
private theorem lpChunk2_9_0 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_1 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 1 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_9_2 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_3 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_4 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_5 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_6 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 6 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_9_7 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 7 = (-32:ℤ) := by decide +kernel
private theorem lpChunk2_9_8 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_9 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_10 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 10 = (-8:ℤ) := by decide +kernel
private theorem lpChunk2_9_11 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 11 = (-31:ℤ) := by decide +kernel
private theorem lpChunk2_9_12 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 12 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_9_13 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 13 = (-30:ℤ) := by decide +kernel
private theorem lpChunk2_9_14 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 14 = (-65:ℤ) := by decide +kernel
private theorem lpChunk2_9_15 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 15 = (-120:ℤ) := by decide +kernel
private theorem lpChunk2_9_16 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_17 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_18 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_19 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_20 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_21 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_22 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_23 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_24 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_25 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_26 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_27 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_28 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_29 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_30 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_31 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_32 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_33 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_34 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_35 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_36 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_37 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_38 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_39 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_40 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_41 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_42 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_43 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_44 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_45 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_46 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_47 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_48 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_49 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_50 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_51 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 51 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_9_52 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_53 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 53 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_9_54 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 54 = (-15:ℤ) := by decide +kernel
private theorem lpChunk2_9_55 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 55 = (-23:ℤ) := by decide +kernel
private theorem lpChunk2_9_56 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_57 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 57 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_9_58 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 58 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_9_59 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 59 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_9_60 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 60 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_9_61 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 61 = (-23:ℤ) := by decide +kernel
private theorem lpChunk2_9_62 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 62 = (-68:ℤ) := by decide +kernel
private theorem lpChunk2_9_63 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 63 = (-108:ℤ) := by decide +kernel
private theorem lpAll2_9 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_9 j.val = lpChunkClaim2_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_9_0
  · exact lpChunk2_9_1
  · exact lpChunk2_9_2
  · exact lpChunk2_9_3
  · exact lpChunk2_9_4
  · exact lpChunk2_9_5
  · exact lpChunk2_9_6
  · exact lpChunk2_9_7
  · exact lpChunk2_9_8
  · exact lpChunk2_9_9
  · exact lpChunk2_9_10
  · exact lpChunk2_9_11
  · exact lpChunk2_9_12
  · exact lpChunk2_9_13
  · exact lpChunk2_9_14
  · exact lpChunk2_9_15
  · exact lpChunk2_9_16
  · exact lpChunk2_9_17
  · exact lpChunk2_9_18
  · exact lpChunk2_9_19
  · exact lpChunk2_9_20
  · exact lpChunk2_9_21
  · exact lpChunk2_9_22
  · exact lpChunk2_9_23
  · exact lpChunk2_9_24
  · exact lpChunk2_9_25
  · exact lpChunk2_9_26
  · exact lpChunk2_9_27
  · exact lpChunk2_9_28
  · exact lpChunk2_9_29
  · exact lpChunk2_9_30
  · exact lpChunk2_9_31
  · exact lpChunk2_9_32
  · exact lpChunk2_9_33
  · exact lpChunk2_9_34
  · exact lpChunk2_9_35
  · exact lpChunk2_9_36
  · exact lpChunk2_9_37
  · exact lpChunk2_9_38
  · exact lpChunk2_9_39
  · exact lpChunk2_9_40
  · exact lpChunk2_9_41
  · exact lpChunk2_9_42
  · exact lpChunk2_9_43
  · exact lpChunk2_9_44
  · exact lpChunk2_9_45
  · exact lpChunk2_9_46
  · exact lpChunk2_9_47
  · exact lpChunk2_9_48
  · exact lpChunk2_9_49
  · exact lpChunk2_9_50
  · exact lpChunk2_9_51
  · exact lpChunk2_9_52
  · exact lpChunk2_9_53
  · exact lpChunk2_9_54
  · exact lpChunk2_9_55
  · exact lpChunk2_9_56
  · exact lpChunk2_9_57
  · exact lpChunk2_9_58
  · exact lpChunk2_9_59
  · exact lpChunk2_9_60
  · exact lpChunk2_9_61
  · exact lpChunk2_9_62
  · exact lpChunk2_9_63
def lpNode2_9 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_9 := .leaf lpCombo2_9
  (lpPass_from_cached_chunks tenOrbitShape2 (shapeKnown 10 tenOrbitShape2) lpAssume2_9 lpCombo2_9 tenOrbitSlotMask2 tenOrbitSlotMask2_checked (fun j => lpChunkClaim2_9[j]!)
    (by decide +kernel) lpAll2_9 (by decide +kernel))

#print axioms lpNode2_9

end UnionClosedBoundary.FiniteMask
