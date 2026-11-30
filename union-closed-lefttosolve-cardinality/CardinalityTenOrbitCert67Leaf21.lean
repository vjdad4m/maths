import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_21 : List ℤ := [0, 0, -3, -2, -2, -2, -27, -20, 0, 0, -10, -5, -11, -5, -44, -12, 0, 0, -10, -5, -10, -5, -44, -7, -2, -5, -20, -8, -20, -7, -21, -18, 0, 0, -6, -3, -5, -3, -33, -20, -1, 0, -14, -5, -14, -5, -44, 0, -2, 0, -14, -5, -14, -5, -44, 0, -3, 0, -12, -7, -12, -7, -5, -31]
private theorem lpChunk67_21_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_21_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 3 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_21_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_21_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_21_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 6 = (-27:ℤ) := by decide +kernel
private theorem lpChunk67_21_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 7 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_21_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 10 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_21_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 11 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 12 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_21_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 13 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 14 = (-44:ℤ) := by decide +kernel
private theorem lpChunk67_21_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 15 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_21_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 18 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_21_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 19 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 20 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_21_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 21 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 22 = (-44:ℤ) := by decide +kernel
private theorem lpChunk67_21_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 23 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_21_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 24 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_21_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 25 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 26 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_21_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 27 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_21_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 28 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_21_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 29 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_21_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 30 = (-21:ℤ) := by decide +kernel
private theorem lpChunk67_21_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 31 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_21_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 34 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_21_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_21_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 36 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 37 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_21_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 38 = (-33:ℤ) := by decide +kernel
private theorem lpChunk67_21_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 39 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_21_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 40 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_21_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 42 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_21_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 43 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 44 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_21_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 45 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 46 = (-44:ℤ) := by decide +kernel
private theorem lpChunk67_21_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 48 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_21_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 50 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_21_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 51 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 52 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_21_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 53 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 54 = (-44:ℤ) := by decide +kernel
private theorem lpChunk67_21_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_21_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_21_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 58 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_21_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 59 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_21_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 60 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_21_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 61 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_21_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 62 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_21_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 63 = (-31:ℤ) := by decide +kernel
private theorem lpAll67_21 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_21 j.val = lpChunkClaim67_21[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_21_0
  · exact lpChunk67_21_1
  · exact lpChunk67_21_2
  · exact lpChunk67_21_3
  · exact lpChunk67_21_4
  · exact lpChunk67_21_5
  · exact lpChunk67_21_6
  · exact lpChunk67_21_7
  · exact lpChunk67_21_8
  · exact lpChunk67_21_9
  · exact lpChunk67_21_10
  · exact lpChunk67_21_11
  · exact lpChunk67_21_12
  · exact lpChunk67_21_13
  · exact lpChunk67_21_14
  · exact lpChunk67_21_15
  · exact lpChunk67_21_16
  · exact lpChunk67_21_17
  · exact lpChunk67_21_18
  · exact lpChunk67_21_19
  · exact lpChunk67_21_20
  · exact lpChunk67_21_21
  · exact lpChunk67_21_22
  · exact lpChunk67_21_23
  · exact lpChunk67_21_24
  · exact lpChunk67_21_25
  · exact lpChunk67_21_26
  · exact lpChunk67_21_27
  · exact lpChunk67_21_28
  · exact lpChunk67_21_29
  · exact lpChunk67_21_30
  · exact lpChunk67_21_31
  · exact lpChunk67_21_32
  · exact lpChunk67_21_33
  · exact lpChunk67_21_34
  · exact lpChunk67_21_35
  · exact lpChunk67_21_36
  · exact lpChunk67_21_37
  · exact lpChunk67_21_38
  · exact lpChunk67_21_39
  · exact lpChunk67_21_40
  · exact lpChunk67_21_41
  · exact lpChunk67_21_42
  · exact lpChunk67_21_43
  · exact lpChunk67_21_44
  · exact lpChunk67_21_45
  · exact lpChunk67_21_46
  · exact lpChunk67_21_47
  · exact lpChunk67_21_48
  · exact lpChunk67_21_49
  · exact lpChunk67_21_50
  · exact lpChunk67_21_51
  · exact lpChunk67_21_52
  · exact lpChunk67_21_53
  · exact lpChunk67_21_54
  · exact lpChunk67_21_55
  · exact lpChunk67_21_56
  · exact lpChunk67_21_57
  · exact lpChunk67_21_58
  · exact lpChunk67_21_59
  · exact lpChunk67_21_60
  · exact lpChunk67_21_61
  · exact lpChunk67_21_62
  · exact lpChunk67_21_63
def lpNode67_21 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_21 := .leaf lpCombo67_21
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_21 lpCombo67_21 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_21[j]!)
    (by decide +kernel) lpAll67_21 (by decide +kernel))

#print axioms lpNode67_21

end UnionClosedBoundary.FiniteMask
