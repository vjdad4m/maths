import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitCert8Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim8_7 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, -7, -1, -1, 0, 0, 0, 0, 0, -17, -12, -11, -2, 0, 0, 0, 0, -9, -2, -2, 0, 0, 0, 0, 0, -27, -6, -14, -1, 0, 0, 0, 0, -40, -10, -16, -2, 0, 0, 0, 0, -52, -24, -24, -15, -32, -14, -14, -25]
private theorem lpChunk8_7_0 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_1 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_2 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_3 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_4 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_5 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_6 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_7 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_8 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 8 = (-4:ℤ) := by decide +kernel
private theorem lpChunk8_7_9 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_10 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_11 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_12 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_13 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_14 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_15 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_16 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 16 = (-7:ℤ) := by decide +kernel
private theorem lpChunk8_7_17 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 17 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_7_18 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_7_19 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_20 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_21 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_22 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_23 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_24 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 24 = (-17:ℤ) := by decide +kernel
private theorem lpChunk8_7_25 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 25 = (-12:ℤ) := by decide +kernel
private theorem lpChunk8_7_26 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 26 = (-11:ℤ) := by decide +kernel
private theorem lpChunk8_7_27 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_7_28 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_29 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_30 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_31 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_32 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 32 = (-9:ℤ) := by decide +kernel
private theorem lpChunk8_7_33 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 33 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_7_34 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 34 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_7_35 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_36 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_37 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_38 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_39 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_40 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 40 = (-27:ℤ) := by decide +kernel
private theorem lpChunk8_7_41 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 41 = (-6:ℤ) := by decide +kernel
private theorem lpChunk8_7_42 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 42 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_7_43 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 43 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_7_44 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_45 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_46 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_47 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_48 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 48 = (-40:ℤ) := by decide +kernel
private theorem lpChunk8_7_49 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 49 = (-10:ℤ) := by decide +kernel
private theorem lpChunk8_7_50 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 50 = (-16:ℤ) := by decide +kernel
private theorem lpChunk8_7_51 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_7_52 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_53 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_54 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_55 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_7_56 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 56 = (-52:ℤ) := by decide +kernel
private theorem lpChunk8_7_57 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 57 = (-24:ℤ) := by decide +kernel
private theorem lpChunk8_7_58 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 58 = (-24:ℤ) := by decide +kernel
private theorem lpChunk8_7_59 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 59 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_7_60 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 60 = (-32:ℤ) := by decide +kernel
private theorem lpChunk8_7_61 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 61 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_7_62 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 62 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_7_63 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 63 = (-25:ℤ) := by decide +kernel
private theorem lpAll8_7 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_7 j.val = lpChunkClaim8_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk8_7_0
  · exact lpChunk8_7_1
  · exact lpChunk8_7_2
  · exact lpChunk8_7_3
  · exact lpChunk8_7_4
  · exact lpChunk8_7_5
  · exact lpChunk8_7_6
  · exact lpChunk8_7_7
  · exact lpChunk8_7_8
  · exact lpChunk8_7_9
  · exact lpChunk8_7_10
  · exact lpChunk8_7_11
  · exact lpChunk8_7_12
  · exact lpChunk8_7_13
  · exact lpChunk8_7_14
  · exact lpChunk8_7_15
  · exact lpChunk8_7_16
  · exact lpChunk8_7_17
  · exact lpChunk8_7_18
  · exact lpChunk8_7_19
  · exact lpChunk8_7_20
  · exact lpChunk8_7_21
  · exact lpChunk8_7_22
  · exact lpChunk8_7_23
  · exact lpChunk8_7_24
  · exact lpChunk8_7_25
  · exact lpChunk8_7_26
  · exact lpChunk8_7_27
  · exact lpChunk8_7_28
  · exact lpChunk8_7_29
  · exact lpChunk8_7_30
  · exact lpChunk8_7_31
  · exact lpChunk8_7_32
  · exact lpChunk8_7_33
  · exact lpChunk8_7_34
  · exact lpChunk8_7_35
  · exact lpChunk8_7_36
  · exact lpChunk8_7_37
  · exact lpChunk8_7_38
  · exact lpChunk8_7_39
  · exact lpChunk8_7_40
  · exact lpChunk8_7_41
  · exact lpChunk8_7_42
  · exact lpChunk8_7_43
  · exact lpChunk8_7_44
  · exact lpChunk8_7_45
  · exact lpChunk8_7_46
  · exact lpChunk8_7_47
  · exact lpChunk8_7_48
  · exact lpChunk8_7_49
  · exact lpChunk8_7_50
  · exact lpChunk8_7_51
  · exact lpChunk8_7_52
  · exact lpChunk8_7_53
  · exact lpChunk8_7_54
  · exact lpChunk8_7_55
  · exact lpChunk8_7_56
  · exact lpChunk8_7_57
  · exact lpChunk8_7_58
  · exact lpChunk8_7_59
  · exact lpChunk8_7_60
  · exact lpChunk8_7_61
  · exact lpChunk8_7_62
  · exact lpChunk8_7_63
def lpNode8_7 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_7 := .leaf lpCombo8_7
  (lpPass_from_cached_chunks tenOrbitShape8 (shapeKnown 10 tenOrbitShape8) lpAssume8_7 lpCombo8_7 tenOrbitSlotMask8 tenOrbitSlotMask8_checked (fun j => lpChunkClaim8_7[j]!)
    (by decide +kernel) lpAll8_7 (by decide +kernel))

#print axioms lpNode8_7

end UnionClosedBoundary.FiniteMask
