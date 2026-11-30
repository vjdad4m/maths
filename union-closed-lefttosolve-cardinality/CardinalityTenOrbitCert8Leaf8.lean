import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitCert8Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim8_8 : List ℤ := [-5, -2, -2, 0, 0, 0, 0, 0, -8, -3, -3, 0, 0, 0, 0, 0, -34, -19, -18, -4, 0, 0, 0, 0, -29, -9, -8, 0, 0, 0, 0, 0, -34, -19, -19, -3, 0, 0, 0, 0, -28, -9, -8, 0, 0, 0, 0, 0, -65, -39, -42, -10, 0, 0, 0, 0, -60, -32, -31, -8, -29, -14, -14, -3]
private theorem lpChunk8_8_0 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 0 = (-5:ℤ) := by decide +kernel
private theorem lpChunk8_8_1 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_8_2 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_8_3 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_4 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_5 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_6 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_7 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_8 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 8 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_8_9 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 9 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_8_10 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 10 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_8_11 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_12 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_13 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_14 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_15 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_16 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 16 = (-34:ℤ) := by decide +kernel
private theorem lpChunk8_8_17 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 17 = (-19:ℤ) := by decide +kernel
private theorem lpChunk8_8_18 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 18 = (-18:ℤ) := by decide +kernel
private theorem lpChunk8_8_19 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 19 = (-4:ℤ) := by decide +kernel
private theorem lpChunk8_8_20 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_21 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_22 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_23 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_24 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 24 = (-29:ℤ) := by decide +kernel
private theorem lpChunk8_8_25 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 25 = (-9:ℤ) := by decide +kernel
private theorem lpChunk8_8_26 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 26 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_8_27 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_28 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_29 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_30 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_31 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_32 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 32 = (-34:ℤ) := by decide +kernel
private theorem lpChunk8_8_33 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 33 = (-19:ℤ) := by decide +kernel
private theorem lpChunk8_8_34 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 34 = (-19:ℤ) := by decide +kernel
private theorem lpChunk8_8_35 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_8_36 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_37 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_38 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_39 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_40 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 40 = (-28:ℤ) := by decide +kernel
private theorem lpChunk8_8_41 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 41 = (-9:ℤ) := by decide +kernel
private theorem lpChunk8_8_42 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 42 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_8_43 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_44 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_45 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_46 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_47 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_48 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 48 = (-65:ℤ) := by decide +kernel
private theorem lpChunk8_8_49 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 49 = (-39:ℤ) := by decide +kernel
private theorem lpChunk8_8_50 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 50 = (-42:ℤ) := by decide +kernel
private theorem lpChunk8_8_51 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 51 = (-10:ℤ) := by decide +kernel
private theorem lpChunk8_8_52 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_53 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_54 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_55 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_8_56 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 56 = (-60:ℤ) := by decide +kernel
private theorem lpChunk8_8_57 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 57 = (-32:ℤ) := by decide +kernel
private theorem lpChunk8_8_58 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 58 = (-31:ℤ) := by decide +kernel
private theorem lpChunk8_8_59 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 59 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_8_60 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 60 = (-29:ℤ) := by decide +kernel
private theorem lpChunk8_8_61 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 61 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_8_62 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 62 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_8_63 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 63 = (-3:ℤ) := by decide +kernel
private theorem lpAll8_8 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_8 j.val = lpChunkClaim8_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk8_8_0
  · exact lpChunk8_8_1
  · exact lpChunk8_8_2
  · exact lpChunk8_8_3
  · exact lpChunk8_8_4
  · exact lpChunk8_8_5
  · exact lpChunk8_8_6
  · exact lpChunk8_8_7
  · exact lpChunk8_8_8
  · exact lpChunk8_8_9
  · exact lpChunk8_8_10
  · exact lpChunk8_8_11
  · exact lpChunk8_8_12
  · exact lpChunk8_8_13
  · exact lpChunk8_8_14
  · exact lpChunk8_8_15
  · exact lpChunk8_8_16
  · exact lpChunk8_8_17
  · exact lpChunk8_8_18
  · exact lpChunk8_8_19
  · exact lpChunk8_8_20
  · exact lpChunk8_8_21
  · exact lpChunk8_8_22
  · exact lpChunk8_8_23
  · exact lpChunk8_8_24
  · exact lpChunk8_8_25
  · exact lpChunk8_8_26
  · exact lpChunk8_8_27
  · exact lpChunk8_8_28
  · exact lpChunk8_8_29
  · exact lpChunk8_8_30
  · exact lpChunk8_8_31
  · exact lpChunk8_8_32
  · exact lpChunk8_8_33
  · exact lpChunk8_8_34
  · exact lpChunk8_8_35
  · exact lpChunk8_8_36
  · exact lpChunk8_8_37
  · exact lpChunk8_8_38
  · exact lpChunk8_8_39
  · exact lpChunk8_8_40
  · exact lpChunk8_8_41
  · exact lpChunk8_8_42
  · exact lpChunk8_8_43
  · exact lpChunk8_8_44
  · exact lpChunk8_8_45
  · exact lpChunk8_8_46
  · exact lpChunk8_8_47
  · exact lpChunk8_8_48
  · exact lpChunk8_8_49
  · exact lpChunk8_8_50
  · exact lpChunk8_8_51
  · exact lpChunk8_8_52
  · exact lpChunk8_8_53
  · exact lpChunk8_8_54
  · exact lpChunk8_8_55
  · exact lpChunk8_8_56
  · exact lpChunk8_8_57
  · exact lpChunk8_8_58
  · exact lpChunk8_8_59
  · exact lpChunk8_8_60
  · exact lpChunk8_8_61
  · exact lpChunk8_8_62
  · exact lpChunk8_8_63
def lpNode8_8 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_8 := .leaf lpCombo8_8
  (lpPass_from_cached_chunks tenOrbitShape8 (shapeKnown 10 tenOrbitShape8) lpAssume8_8 lpCombo8_8 tenOrbitSlotMask8 tenOrbitSlotMask8_checked (fun j => lpChunkClaim8_8[j]!)
    (by decide +kernel) lpAll8_8 (by decide +kernel))

#print axioms lpNode8_8

end UnionClosedBoundary.FiniteMask
