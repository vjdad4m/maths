import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitCert8Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim8_15 : List ℤ := [0, -5, -5, -21, 0, 0, 0, 0, -11, -30, -31, -65, 0, 0, 0, 0, -7, 0, 0, -1, 0, 0, 0, 0, 0, -4, -5, -16, 0, 0, 0, 0, -6, -22, -18, -36, 0, 0, 0, 0, -29, -76, -58, -114, 0, 0, 0, 0, 0, -1, -2, -1, 0, 0, 0, 0, -5, -16, -14, -25, 0, -8, -8, -41]
private theorem lpChunk8_15_0 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_1 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 1 = (-5:ℤ) := by decide +kernel
private theorem lpChunk8_15_2 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 2 = (-5:ℤ) := by decide +kernel
private theorem lpChunk8_15_3 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 3 = (-21:ℤ) := by decide +kernel
private theorem lpChunk8_15_4 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_5 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_6 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_7 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_8 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 8 = (-11:ℤ) := by decide +kernel
private theorem lpChunk8_15_9 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 9 = (-30:ℤ) := by decide +kernel
private theorem lpChunk8_15_10 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 10 = (-31:ℤ) := by decide +kernel
private theorem lpChunk8_15_11 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 11 = (-65:ℤ) := by decide +kernel
private theorem lpChunk8_15_12 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_13 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_14 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_15 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_16 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 16 = (-7:ℤ) := by decide +kernel
private theorem lpChunk8_15_17 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_18 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_19 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 19 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_15_20 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_21 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_22 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_23 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_24 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_25 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 25 = (-4:ℤ) := by decide +kernel
private theorem lpChunk8_15_26 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 26 = (-5:ℤ) := by decide +kernel
private theorem lpChunk8_15_27 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 27 = (-16:ℤ) := by decide +kernel
private theorem lpChunk8_15_28 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_29 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_30 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_31 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_32 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 32 = (-6:ℤ) := by decide +kernel
private theorem lpChunk8_15_33 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 33 = (-22:ℤ) := by decide +kernel
private theorem lpChunk8_15_34 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 34 = (-18:ℤ) := by decide +kernel
private theorem lpChunk8_15_35 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 35 = (-36:ℤ) := by decide +kernel
private theorem lpChunk8_15_36 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_37 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_38 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_39 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_40 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 40 = (-29:ℤ) := by decide +kernel
private theorem lpChunk8_15_41 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 41 = (-76:ℤ) := by decide +kernel
private theorem lpChunk8_15_42 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 42 = (-58:ℤ) := by decide +kernel
private theorem lpChunk8_15_43 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 43 = (-114:ℤ) := by decide +kernel
private theorem lpChunk8_15_44 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_45 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_46 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_47 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_48 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_49 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 49 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_15_50 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_15_51 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_15_52 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_53 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_54 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_55 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_56 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 56 = (-5:ℤ) := by decide +kernel
private theorem lpChunk8_15_57 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 57 = (-16:ℤ) := by decide +kernel
private theorem lpChunk8_15_58 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 58 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_15_59 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 59 = (-25:ℤ) := by decide +kernel
private theorem lpChunk8_15_60 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_15_61 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 61 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_15_62 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 62 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_15_63 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 63 = (-41:ℤ) := by decide +kernel
private theorem lpAll8_15 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_15 j.val = lpChunkClaim8_15[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk8_15_0
  · exact lpChunk8_15_1
  · exact lpChunk8_15_2
  · exact lpChunk8_15_3
  · exact lpChunk8_15_4
  · exact lpChunk8_15_5
  · exact lpChunk8_15_6
  · exact lpChunk8_15_7
  · exact lpChunk8_15_8
  · exact lpChunk8_15_9
  · exact lpChunk8_15_10
  · exact lpChunk8_15_11
  · exact lpChunk8_15_12
  · exact lpChunk8_15_13
  · exact lpChunk8_15_14
  · exact lpChunk8_15_15
  · exact lpChunk8_15_16
  · exact lpChunk8_15_17
  · exact lpChunk8_15_18
  · exact lpChunk8_15_19
  · exact lpChunk8_15_20
  · exact lpChunk8_15_21
  · exact lpChunk8_15_22
  · exact lpChunk8_15_23
  · exact lpChunk8_15_24
  · exact lpChunk8_15_25
  · exact lpChunk8_15_26
  · exact lpChunk8_15_27
  · exact lpChunk8_15_28
  · exact lpChunk8_15_29
  · exact lpChunk8_15_30
  · exact lpChunk8_15_31
  · exact lpChunk8_15_32
  · exact lpChunk8_15_33
  · exact lpChunk8_15_34
  · exact lpChunk8_15_35
  · exact lpChunk8_15_36
  · exact lpChunk8_15_37
  · exact lpChunk8_15_38
  · exact lpChunk8_15_39
  · exact lpChunk8_15_40
  · exact lpChunk8_15_41
  · exact lpChunk8_15_42
  · exact lpChunk8_15_43
  · exact lpChunk8_15_44
  · exact lpChunk8_15_45
  · exact lpChunk8_15_46
  · exact lpChunk8_15_47
  · exact lpChunk8_15_48
  · exact lpChunk8_15_49
  · exact lpChunk8_15_50
  · exact lpChunk8_15_51
  · exact lpChunk8_15_52
  · exact lpChunk8_15_53
  · exact lpChunk8_15_54
  · exact lpChunk8_15_55
  · exact lpChunk8_15_56
  · exact lpChunk8_15_57
  · exact lpChunk8_15_58
  · exact lpChunk8_15_59
  · exact lpChunk8_15_60
  · exact lpChunk8_15_61
  · exact lpChunk8_15_62
  · exact lpChunk8_15_63
def lpNode8_15 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_15 := .leaf lpCombo8_15
  (lpPass_from_cached_chunks tenOrbitShape8 (shapeKnown 10 tenOrbitShape8) lpAssume8_15 lpCombo8_15 tenOrbitSlotMask8 tenOrbitSlotMask8_checked (fun j => lpChunkClaim8_15[j]!)
    (by decide +kernel) lpAll8_15 (by decide +kernel))

#print axioms lpNode8_15

end UnionClosedBoundary.FiniteMask
