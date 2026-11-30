import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_24 : List ℤ := [-1, -2, -3, -6, -4, -12, -10, -11, -3, -11, -11, -12, -19, -17, -23, -15, -4, -10, -10, -11, -19, -17, -17, -10, -17, -19, -17, -16, -32, -26, -25, -15, 0, 0, 0, 0, -1, -2, -3, -1, -1, -2, -2, -1, -6, -3, -2, -2, -1, -2, -3, -1, -6, -2, -2, 0, -6, -2, -2, -4, -10, -4, -4, -3]
private theorem lpChunk67_24_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_24_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_24_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 3 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_24_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_24_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 5 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_24_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 6 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_24_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 7 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_24_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 8 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_24_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 9 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_24_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 10 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_24_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 11 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_24_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 12 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_24_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 13 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_24_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 14 = (-23:ℤ) := by decide +kernel
private theorem lpChunk67_24_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 15 = (-15:ℤ) := by decide +kernel
private theorem lpChunk67_24_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 16 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_24_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 17 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_24_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 18 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_24_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 19 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_24_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 20 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_24_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 21 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_24_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 22 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_24_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 23 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_24_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 24 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_24_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 25 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_24_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 26 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_24_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 27 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_24_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 28 = (-32:ℤ) := by decide +kernel
private theorem lpChunk67_24_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 29 = (-26:ℤ) := by decide +kernel
private theorem lpChunk67_24_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 30 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_24_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 31 = (-15:ℤ) := by decide +kernel
private theorem lpChunk67_24_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_24_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_24_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_24_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_24_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 36 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_24_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 37 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 38 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_24_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 39 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_24_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 40 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_24_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 42 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 43 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_24_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 44 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_24_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 45 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_24_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 46 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 47 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 48 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_24_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_24_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_24_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 52 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_24_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 54 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_24_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 56 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_24_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 57 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 58 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_24_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 59 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_24_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 60 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_24_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 61 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_24_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 62 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_24_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 63 = (-3:ℤ) := by decide +kernel
private theorem lpAll67_24 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_24 j.val = lpChunkClaim67_24[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_24_0
  · exact lpChunk67_24_1
  · exact lpChunk67_24_2
  · exact lpChunk67_24_3
  · exact lpChunk67_24_4
  · exact lpChunk67_24_5
  · exact lpChunk67_24_6
  · exact lpChunk67_24_7
  · exact lpChunk67_24_8
  · exact lpChunk67_24_9
  · exact lpChunk67_24_10
  · exact lpChunk67_24_11
  · exact lpChunk67_24_12
  · exact lpChunk67_24_13
  · exact lpChunk67_24_14
  · exact lpChunk67_24_15
  · exact lpChunk67_24_16
  · exact lpChunk67_24_17
  · exact lpChunk67_24_18
  · exact lpChunk67_24_19
  · exact lpChunk67_24_20
  · exact lpChunk67_24_21
  · exact lpChunk67_24_22
  · exact lpChunk67_24_23
  · exact lpChunk67_24_24
  · exact lpChunk67_24_25
  · exact lpChunk67_24_26
  · exact lpChunk67_24_27
  · exact lpChunk67_24_28
  · exact lpChunk67_24_29
  · exact lpChunk67_24_30
  · exact lpChunk67_24_31
  · exact lpChunk67_24_32
  · exact lpChunk67_24_33
  · exact lpChunk67_24_34
  · exact lpChunk67_24_35
  · exact lpChunk67_24_36
  · exact lpChunk67_24_37
  · exact lpChunk67_24_38
  · exact lpChunk67_24_39
  · exact lpChunk67_24_40
  · exact lpChunk67_24_41
  · exact lpChunk67_24_42
  · exact lpChunk67_24_43
  · exact lpChunk67_24_44
  · exact lpChunk67_24_45
  · exact lpChunk67_24_46
  · exact lpChunk67_24_47
  · exact lpChunk67_24_48
  · exact lpChunk67_24_49
  · exact lpChunk67_24_50
  · exact lpChunk67_24_51
  · exact lpChunk67_24_52
  · exact lpChunk67_24_53
  · exact lpChunk67_24_54
  · exact lpChunk67_24_55
  · exact lpChunk67_24_56
  · exact lpChunk67_24_57
  · exact lpChunk67_24_58
  · exact lpChunk67_24_59
  · exact lpChunk67_24_60
  · exact lpChunk67_24_61
  · exact lpChunk67_24_62
  · exact lpChunk67_24_63
def lpNode67_24 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_24 := .leaf lpCombo67_24
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_24 lpCombo67_24 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_24[j]!)
    (by decide +kernel) lpAll67_24 (by decide +kernel))

#print axioms lpNode67_24

end UnionClosedBoundary.FiniteMask
