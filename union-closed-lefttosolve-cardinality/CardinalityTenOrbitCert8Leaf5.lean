import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitCert8Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim8_5 : List ℤ := [-4, 0, -9, -5, 0, 0, 0, 0, -58, -52, -72, -33, 0, 0, 0, 0, -28, -22, -42, -18, 0, 0, 0, 0, -96, -65, -90, -21, 0, 0, 0, 0, 0, 0, -8, -2, 0, 0, 0, 0, -53, -23, -38, -6, 0, 0, 0, 0, -22, -9, -18, -3, 0, 0, 0, 0, -46, -9, -12, -3, -57, -11, -14, 0]
private theorem lpChunk8_5_0 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk8_5_1 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_2 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 2 = (-9:ℤ) := by decide +kernel
private theorem lpChunk8_5_3 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 3 = (-5:ℤ) := by decide +kernel
private theorem lpChunk8_5_4 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_5 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_6 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_7 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_8 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 8 = (-58:ℤ) := by decide +kernel
private theorem lpChunk8_5_9 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 9 = (-52:ℤ) := by decide +kernel
private theorem lpChunk8_5_10 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 10 = (-72:ℤ) := by decide +kernel
private theorem lpChunk8_5_11 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 11 = (-33:ℤ) := by decide +kernel
private theorem lpChunk8_5_12 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_13 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_14 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_15 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_16 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 16 = (-28:ℤ) := by decide +kernel
private theorem lpChunk8_5_17 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 17 = (-22:ℤ) := by decide +kernel
private theorem lpChunk8_5_18 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 18 = (-42:ℤ) := by decide +kernel
private theorem lpChunk8_5_19 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 19 = (-18:ℤ) := by decide +kernel
private theorem lpChunk8_5_20 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_21 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_22 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_23 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_24 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 24 = (-96:ℤ) := by decide +kernel
private theorem lpChunk8_5_25 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 25 = (-65:ℤ) := by decide +kernel
private theorem lpChunk8_5_26 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 26 = (-90:ℤ) := by decide +kernel
private theorem lpChunk8_5_27 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 27 = (-21:ℤ) := by decide +kernel
private theorem lpChunk8_5_28 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_29 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_30 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_31 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_32 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_33 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_34 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 34 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_5_35 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 35 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_5_36 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_37 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_38 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_39 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_40 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 40 = (-53:ℤ) := by decide +kernel
private theorem lpChunk8_5_41 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 41 = (-23:ℤ) := by decide +kernel
private theorem lpChunk8_5_42 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 42 = (-38:ℤ) := by decide +kernel
private theorem lpChunk8_5_43 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 43 = (-6:ℤ) := by decide +kernel
private theorem lpChunk8_5_44 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_45 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_46 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_47 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_48 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 48 = (-22:ℤ) := by decide +kernel
private theorem lpChunk8_5_49 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 49 = (-9:ℤ) := by decide +kernel
private theorem lpChunk8_5_50 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 50 = (-18:ℤ) := by decide +kernel
private theorem lpChunk8_5_51 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_5_52 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_53 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_54 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_55 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_5_56 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 56 = (-46:ℤ) := by decide +kernel
private theorem lpChunk8_5_57 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 57 = (-9:ℤ) := by decide +kernel
private theorem lpChunk8_5_58 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 58 = (-12:ℤ) := by decide +kernel
private theorem lpChunk8_5_59 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 59 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_5_60 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 60 = (-57:ℤ) := by decide +kernel
private theorem lpChunk8_5_61 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 61 = (-11:ℤ) := by decide +kernel
private theorem lpChunk8_5_62 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 62 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_5_63 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 63 = (0:ℤ) := by decide +kernel
private theorem lpAll8_5 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_5 j.val = lpChunkClaim8_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk8_5_0
  · exact lpChunk8_5_1
  · exact lpChunk8_5_2
  · exact lpChunk8_5_3
  · exact lpChunk8_5_4
  · exact lpChunk8_5_5
  · exact lpChunk8_5_6
  · exact lpChunk8_5_7
  · exact lpChunk8_5_8
  · exact lpChunk8_5_9
  · exact lpChunk8_5_10
  · exact lpChunk8_5_11
  · exact lpChunk8_5_12
  · exact lpChunk8_5_13
  · exact lpChunk8_5_14
  · exact lpChunk8_5_15
  · exact lpChunk8_5_16
  · exact lpChunk8_5_17
  · exact lpChunk8_5_18
  · exact lpChunk8_5_19
  · exact lpChunk8_5_20
  · exact lpChunk8_5_21
  · exact lpChunk8_5_22
  · exact lpChunk8_5_23
  · exact lpChunk8_5_24
  · exact lpChunk8_5_25
  · exact lpChunk8_5_26
  · exact lpChunk8_5_27
  · exact lpChunk8_5_28
  · exact lpChunk8_5_29
  · exact lpChunk8_5_30
  · exact lpChunk8_5_31
  · exact lpChunk8_5_32
  · exact lpChunk8_5_33
  · exact lpChunk8_5_34
  · exact lpChunk8_5_35
  · exact lpChunk8_5_36
  · exact lpChunk8_5_37
  · exact lpChunk8_5_38
  · exact lpChunk8_5_39
  · exact lpChunk8_5_40
  · exact lpChunk8_5_41
  · exact lpChunk8_5_42
  · exact lpChunk8_5_43
  · exact lpChunk8_5_44
  · exact lpChunk8_5_45
  · exact lpChunk8_5_46
  · exact lpChunk8_5_47
  · exact lpChunk8_5_48
  · exact lpChunk8_5_49
  · exact lpChunk8_5_50
  · exact lpChunk8_5_51
  · exact lpChunk8_5_52
  · exact lpChunk8_5_53
  · exact lpChunk8_5_54
  · exact lpChunk8_5_55
  · exact lpChunk8_5_56
  · exact lpChunk8_5_57
  · exact lpChunk8_5_58
  · exact lpChunk8_5_59
  · exact lpChunk8_5_60
  · exact lpChunk8_5_61
  · exact lpChunk8_5_62
  · exact lpChunk8_5_63
def lpNode8_5 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_5 := .leaf lpCombo8_5
  (lpPass_from_cached_chunks tenOrbitShape8 (shapeKnown 10 tenOrbitShape8) lpAssume8_5 lpCombo8_5 tenOrbitSlotMask8 tenOrbitSlotMask8_checked (fun j => lpChunkClaim8_5[j]!)
    (by decide +kernel) lpAll8_5 (by decide +kernel))

#print axioms lpNode8_5

end UnionClosedBoundary.FiniteMask
