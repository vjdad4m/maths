import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitCert8Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim8_14 : List ℤ := [-3, -6, -8, -16, 0, 0, 0, 0, -2, -1, 0, -2, 0, 0, 0, 0, -4, -7, -9, -17, 0, 0, 0, 0, 0, -3, -2, -8, 0, 0, 0, 0, -8, -16, -14, -14, 0, 0, 0, 0, -1, -3, -4, -6, 0, 0, 0, 0, -7, -11, -15, -3, 0, 0, 0, 0, -3, -9, -10, -14, -1, -2, -2, -13]
private theorem lpChunk8_14_0 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_14_1 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 1 = (-6:ℤ) := by decide +kernel
private theorem lpChunk8_14_2 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_14_3 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 3 = (-16:ℤ) := by decide +kernel
private theorem lpChunk8_14_4 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_5 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_6 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_7 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_8 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_14_9 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 9 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_14_10 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_11 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 11 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_14_12 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_13 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_14 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_15 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_16 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 16 = (-4:ℤ) := by decide +kernel
private theorem lpChunk8_14_17 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 17 = (-7:ℤ) := by decide +kernel
private theorem lpChunk8_14_18 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 18 = (-9:ℤ) := by decide +kernel
private theorem lpChunk8_14_19 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 19 = (-17:ℤ) := by decide +kernel
private theorem lpChunk8_14_20 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_21 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_22 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_23 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_24 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_25 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_14_26 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 26 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_14_27 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 27 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_14_28 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_29 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_30 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_31 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_32 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 32 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_14_33 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 33 = (-16:ℤ) := by decide +kernel
private theorem lpChunk8_14_34 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 34 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_14_35 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 35 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_14_36 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_37 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_38 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_39 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_40 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 40 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_14_41 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 41 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_14_42 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 42 = (-4:ℤ) := by decide +kernel
private theorem lpChunk8_14_43 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 43 = (-6:ℤ) := by decide +kernel
private theorem lpChunk8_14_44 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_45 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_46 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_47 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_48 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 48 = (-7:ℤ) := by decide +kernel
private theorem lpChunk8_14_49 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 49 = (-11:ℤ) := by decide +kernel
private theorem lpChunk8_14_50 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 50 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_14_51 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_14_52 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_53 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_54 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_55 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_14_56 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_14_57 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 57 = (-9:ℤ) := by decide +kernel
private theorem lpChunk8_14_58 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 58 = (-10:ℤ) := by decide +kernel
private theorem lpChunk8_14_59 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 59 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_14_60 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_14_61 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 61 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_14_62 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_14_63 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 63 = (-13:ℤ) := by decide +kernel
private theorem lpAll8_14 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_14 j.val = lpChunkClaim8_14[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk8_14_0
  · exact lpChunk8_14_1
  · exact lpChunk8_14_2
  · exact lpChunk8_14_3
  · exact lpChunk8_14_4
  · exact lpChunk8_14_5
  · exact lpChunk8_14_6
  · exact lpChunk8_14_7
  · exact lpChunk8_14_8
  · exact lpChunk8_14_9
  · exact lpChunk8_14_10
  · exact lpChunk8_14_11
  · exact lpChunk8_14_12
  · exact lpChunk8_14_13
  · exact lpChunk8_14_14
  · exact lpChunk8_14_15
  · exact lpChunk8_14_16
  · exact lpChunk8_14_17
  · exact lpChunk8_14_18
  · exact lpChunk8_14_19
  · exact lpChunk8_14_20
  · exact lpChunk8_14_21
  · exact lpChunk8_14_22
  · exact lpChunk8_14_23
  · exact lpChunk8_14_24
  · exact lpChunk8_14_25
  · exact lpChunk8_14_26
  · exact lpChunk8_14_27
  · exact lpChunk8_14_28
  · exact lpChunk8_14_29
  · exact lpChunk8_14_30
  · exact lpChunk8_14_31
  · exact lpChunk8_14_32
  · exact lpChunk8_14_33
  · exact lpChunk8_14_34
  · exact lpChunk8_14_35
  · exact lpChunk8_14_36
  · exact lpChunk8_14_37
  · exact lpChunk8_14_38
  · exact lpChunk8_14_39
  · exact lpChunk8_14_40
  · exact lpChunk8_14_41
  · exact lpChunk8_14_42
  · exact lpChunk8_14_43
  · exact lpChunk8_14_44
  · exact lpChunk8_14_45
  · exact lpChunk8_14_46
  · exact lpChunk8_14_47
  · exact lpChunk8_14_48
  · exact lpChunk8_14_49
  · exact lpChunk8_14_50
  · exact lpChunk8_14_51
  · exact lpChunk8_14_52
  · exact lpChunk8_14_53
  · exact lpChunk8_14_54
  · exact lpChunk8_14_55
  · exact lpChunk8_14_56
  · exact lpChunk8_14_57
  · exact lpChunk8_14_58
  · exact lpChunk8_14_59
  · exact lpChunk8_14_60
  · exact lpChunk8_14_61
  · exact lpChunk8_14_62
  · exact lpChunk8_14_63
def lpNode8_14 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_14 := .leaf lpCombo8_14
  (lpPass_from_cached_chunks tenOrbitShape8 (shapeKnown 10 tenOrbitShape8) lpAssume8_14 lpCombo8_14 tenOrbitSlotMask8 tenOrbitSlotMask8_checked (fun j => lpChunkClaim8_14[j]!)
    (by decide +kernel) lpAll8_14 (by decide +kernel))

#print axioms lpNode8_14

end UnionClosedBoundary.FiniteMask
