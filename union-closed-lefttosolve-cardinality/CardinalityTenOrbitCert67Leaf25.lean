import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_25 : List ℤ := [-3, -10, -5, -10, -5, -12, -1, -7, -20, -49, -13, -26, -13, -25, -2, -26, -5, -10, -2, -1, -2, -1, 0, -4, -20, -30, -8, -7, -8, -8, 0, -19, -5, -10, -2, -1, -2, -1, 0, -5, -18, -31, -8, -7, -8, -7, 0, -21, -1, -5, 0, 0, 0, -3, 0, -1, -12, -17, 0, -9, -4, -9, 0, -22]
private theorem lpChunk67_25_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_25_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 1 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_25_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 2 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_25_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 3 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_25_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 4 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_25_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 5 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_25_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 6 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_25_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 7 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_25_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 8 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_25_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 9 = (-49:ℤ) := by decide +kernel
private theorem lpChunk67_25_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 10 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_25_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 11 = (-26:ℤ) := by decide +kernel
private theorem lpChunk67_25_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 12 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_25_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 13 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_25_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_25_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 15 = (-26:ℤ) := by decide +kernel
private theorem lpChunk67_25_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 16 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_25_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 17 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_25_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 18 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_25_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 19 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_25_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_25_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 21 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_25_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_25_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 23 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_25_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 24 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_25_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 25 = (-30:ℤ) := by decide +kernel
private theorem lpChunk67_25_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 26 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_25_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 27 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_25_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 28 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_25_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 29 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_25_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_25_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 31 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_25_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 32 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_25_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 33 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_25_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 34 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_25_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 35 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_25_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_25_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 37 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_25_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_25_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 39 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_25_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 40 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_25_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 41 = (-31:ℤ) := by decide +kernel
private theorem lpChunk67_25_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 42 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_25_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 43 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_25_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 44 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_25_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 45 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_25_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_25_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 47 = (-21:ℤ) := by decide +kernel
private theorem lpChunk67_25_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 48 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_25_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 49 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_25_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_25_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_25_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_25_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 53 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_25_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_25_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 55 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_25_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 56 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_25_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 57 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_25_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_25_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 59 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_25_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 60 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_25_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 61 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_25_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_25_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 63 = (-22:ℤ) := by decide +kernel
private theorem lpAll67_25 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_25 j.val = lpChunkClaim67_25[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_25_0
  · exact lpChunk67_25_1
  · exact lpChunk67_25_2
  · exact lpChunk67_25_3
  · exact lpChunk67_25_4
  · exact lpChunk67_25_5
  · exact lpChunk67_25_6
  · exact lpChunk67_25_7
  · exact lpChunk67_25_8
  · exact lpChunk67_25_9
  · exact lpChunk67_25_10
  · exact lpChunk67_25_11
  · exact lpChunk67_25_12
  · exact lpChunk67_25_13
  · exact lpChunk67_25_14
  · exact lpChunk67_25_15
  · exact lpChunk67_25_16
  · exact lpChunk67_25_17
  · exact lpChunk67_25_18
  · exact lpChunk67_25_19
  · exact lpChunk67_25_20
  · exact lpChunk67_25_21
  · exact lpChunk67_25_22
  · exact lpChunk67_25_23
  · exact lpChunk67_25_24
  · exact lpChunk67_25_25
  · exact lpChunk67_25_26
  · exact lpChunk67_25_27
  · exact lpChunk67_25_28
  · exact lpChunk67_25_29
  · exact lpChunk67_25_30
  · exact lpChunk67_25_31
  · exact lpChunk67_25_32
  · exact lpChunk67_25_33
  · exact lpChunk67_25_34
  · exact lpChunk67_25_35
  · exact lpChunk67_25_36
  · exact lpChunk67_25_37
  · exact lpChunk67_25_38
  · exact lpChunk67_25_39
  · exact lpChunk67_25_40
  · exact lpChunk67_25_41
  · exact lpChunk67_25_42
  · exact lpChunk67_25_43
  · exact lpChunk67_25_44
  · exact lpChunk67_25_45
  · exact lpChunk67_25_46
  · exact lpChunk67_25_47
  · exact lpChunk67_25_48
  · exact lpChunk67_25_49
  · exact lpChunk67_25_50
  · exact lpChunk67_25_51
  · exact lpChunk67_25_52
  · exact lpChunk67_25_53
  · exact lpChunk67_25_54
  · exact lpChunk67_25_55
  · exact lpChunk67_25_56
  · exact lpChunk67_25_57
  · exact lpChunk67_25_58
  · exact lpChunk67_25_59
  · exact lpChunk67_25_60
  · exact lpChunk67_25_61
  · exact lpChunk67_25_62
  · exact lpChunk67_25_63
def lpNode67_25 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_25 := .leaf lpCombo67_25
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_25 lpCombo67_25 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_25[j]!)
    (by decide +kernel) lpAll67_25 (by decide +kernel))

#print axioms lpNode67_25

end UnionClosedBoundary.FiniteMask
