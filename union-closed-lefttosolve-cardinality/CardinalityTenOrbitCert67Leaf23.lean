import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_23 : List ℤ := [-9, -14, -19, -17, -21, -18, -29, -12, -20, -19, -29, -9, -29, -10, -23, -2, -20, -19, -29, -10, -29, -10, -22, -2, -31, -10, -21, -4, -23, -2, -8, 0, -16, -14, -23, -7, -23, -7, -16, -1, -23, -8, -16, -1, -17, -1, -7, 0, -24, -8, -17, -1, -17, -1, -7, 0, -17, -2, -6, 0, -6, 0, 0, 0]
private theorem lpChunk67_23_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 0 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_23_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 1 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_23_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 2 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_23_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 3 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_23_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 4 = (-21:ℤ) := by decide +kernel
private theorem lpChunk67_23_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 5 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_23_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 6 = (-29:ℤ) := by decide +kernel
private theorem lpChunk67_23_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 7 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_23_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 8 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_23_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 9 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_23_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 10 = (-29:ℤ) := by decide +kernel
private theorem lpChunk67_23_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 11 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_23_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 12 = (-29:ℤ) := by decide +kernel
private theorem lpChunk67_23_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 13 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_23_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 14 = (-23:ℤ) := by decide +kernel
private theorem lpChunk67_23_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 15 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_23_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 16 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_23_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 17 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_23_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 18 = (-29:ℤ) := by decide +kernel
private theorem lpChunk67_23_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 19 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_23_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 20 = (-29:ℤ) := by decide +kernel
private theorem lpChunk67_23_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 21 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_23_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 22 = (-22:ℤ) := by decide +kernel
private theorem lpChunk67_23_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 23 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_23_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 24 = (-31:ℤ) := by decide +kernel
private theorem lpChunk67_23_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 25 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_23_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 26 = (-21:ℤ) := by decide +kernel
private theorem lpChunk67_23_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 27 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_23_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 28 = (-23:ℤ) := by decide +kernel
private theorem lpChunk67_23_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_23_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 30 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_23_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_23_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 32 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_23_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 33 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_23_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 34 = (-23:ℤ) := by decide +kernel
private theorem lpChunk67_23_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 35 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_23_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 36 = (-23:ℤ) := by decide +kernel
private theorem lpChunk67_23_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 37 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_23_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 38 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_23_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 39 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_23_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 40 = (-23:ℤ) := by decide +kernel
private theorem lpChunk67_23_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 41 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_23_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 42 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_23_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 43 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_23_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 44 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_23_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 45 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_23_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 46 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_23_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_23_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 48 = (-24:ℤ) := by decide +kernel
private theorem lpChunk67_23_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 49 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_23_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 50 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_23_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_23_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 52 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_23_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 53 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_23_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 54 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_23_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_23_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 56 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_23_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 57 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_23_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 58 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_23_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_23_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 60 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_23_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_23_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_23_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 63 = (0:ℤ) := by decide +kernel
private theorem lpAll67_23 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_23 j.val = lpChunkClaim67_23[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_23_0
  · exact lpChunk67_23_1
  · exact lpChunk67_23_2
  · exact lpChunk67_23_3
  · exact lpChunk67_23_4
  · exact lpChunk67_23_5
  · exact lpChunk67_23_6
  · exact lpChunk67_23_7
  · exact lpChunk67_23_8
  · exact lpChunk67_23_9
  · exact lpChunk67_23_10
  · exact lpChunk67_23_11
  · exact lpChunk67_23_12
  · exact lpChunk67_23_13
  · exact lpChunk67_23_14
  · exact lpChunk67_23_15
  · exact lpChunk67_23_16
  · exact lpChunk67_23_17
  · exact lpChunk67_23_18
  · exact lpChunk67_23_19
  · exact lpChunk67_23_20
  · exact lpChunk67_23_21
  · exact lpChunk67_23_22
  · exact lpChunk67_23_23
  · exact lpChunk67_23_24
  · exact lpChunk67_23_25
  · exact lpChunk67_23_26
  · exact lpChunk67_23_27
  · exact lpChunk67_23_28
  · exact lpChunk67_23_29
  · exact lpChunk67_23_30
  · exact lpChunk67_23_31
  · exact lpChunk67_23_32
  · exact lpChunk67_23_33
  · exact lpChunk67_23_34
  · exact lpChunk67_23_35
  · exact lpChunk67_23_36
  · exact lpChunk67_23_37
  · exact lpChunk67_23_38
  · exact lpChunk67_23_39
  · exact lpChunk67_23_40
  · exact lpChunk67_23_41
  · exact lpChunk67_23_42
  · exact lpChunk67_23_43
  · exact lpChunk67_23_44
  · exact lpChunk67_23_45
  · exact lpChunk67_23_46
  · exact lpChunk67_23_47
  · exact lpChunk67_23_48
  · exact lpChunk67_23_49
  · exact lpChunk67_23_50
  · exact lpChunk67_23_51
  · exact lpChunk67_23_52
  · exact lpChunk67_23_53
  · exact lpChunk67_23_54
  · exact lpChunk67_23_55
  · exact lpChunk67_23_56
  · exact lpChunk67_23_57
  · exact lpChunk67_23_58
  · exact lpChunk67_23_59
  · exact lpChunk67_23_60
  · exact lpChunk67_23_61
  · exact lpChunk67_23_62
  · exact lpChunk67_23_63
def lpNode67_23 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_23 := .leaf lpCombo67_23
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_23 lpCombo67_23 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_23[j]!)
    (by decide +kernel) lpAll67_23 (by decide +kernel))

#print axioms lpNode67_23

end UnionClosedBoundary.FiniteMask
