import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_37 : List ℤ := [-1, -2, -2, -16, 0, -10, -14, -27, 0, -7, -6, -21, -3, -11, -13, -29, 0, -3, -3, -11, -1, -9, -9, -16, 0, -4, -4, -14, -2, -5, -5, -20, 0, -3, -3, -11, -1, -9, -10, -16, 0, -4, -4, -15, -2, -5, -5, -18, 0, -3, -2, -5, 0, -4, -4, -6, 0, -2, -2, -3, -1, -3, -3, -11]
private theorem lpChunk67_37_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_37_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_37_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_37_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 3 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_37_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_37_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 5 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_37_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 6 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_37_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 7 = (-27:ℤ) := by decide +kernel
private theorem lpChunk67_37_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_37_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 9 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_37_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 10 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_37_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 11 = (-21:ℤ) := by decide +kernel
private theorem lpChunk67_37_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 12 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_37_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 13 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_37_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 14 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_37_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 15 = (-29:ℤ) := by decide +kernel
private theorem lpChunk67_37_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_37_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 17 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_37_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 18 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_37_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 19 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_37_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_37_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 21 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_37_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 22 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_37_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 23 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_37_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_37_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 25 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_37_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 26 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_37_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 27 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_37_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 28 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_37_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 29 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_37_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 30 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_37_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 31 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_37_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_37_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 33 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_37_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_37_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 35 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_37_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 36 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_37_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 37 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_37_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 38 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_37_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 39 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_37_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_37_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 41 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_37_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 42 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_37_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 43 = (-15:ℤ) := by decide +kernel
private theorem lpChunk67_37_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_37_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 45 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_37_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 46 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_37_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 47 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_37_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_37_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_37_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_37_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 51 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_37_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_37_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 53 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_37_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 54 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_37_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 55 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_37_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_37_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 57 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_37_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 58 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_37_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 59 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_37_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_37_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 61 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_37_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 62 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_37_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 63 = (-11:ℤ) := by decide +kernel
private theorem lpAll67_37 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_37 j.val = lpChunkClaim67_37[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_37_0
  · exact lpChunk67_37_1
  · exact lpChunk67_37_2
  · exact lpChunk67_37_3
  · exact lpChunk67_37_4
  · exact lpChunk67_37_5
  · exact lpChunk67_37_6
  · exact lpChunk67_37_7
  · exact lpChunk67_37_8
  · exact lpChunk67_37_9
  · exact lpChunk67_37_10
  · exact lpChunk67_37_11
  · exact lpChunk67_37_12
  · exact lpChunk67_37_13
  · exact lpChunk67_37_14
  · exact lpChunk67_37_15
  · exact lpChunk67_37_16
  · exact lpChunk67_37_17
  · exact lpChunk67_37_18
  · exact lpChunk67_37_19
  · exact lpChunk67_37_20
  · exact lpChunk67_37_21
  · exact lpChunk67_37_22
  · exact lpChunk67_37_23
  · exact lpChunk67_37_24
  · exact lpChunk67_37_25
  · exact lpChunk67_37_26
  · exact lpChunk67_37_27
  · exact lpChunk67_37_28
  · exact lpChunk67_37_29
  · exact lpChunk67_37_30
  · exact lpChunk67_37_31
  · exact lpChunk67_37_32
  · exact lpChunk67_37_33
  · exact lpChunk67_37_34
  · exact lpChunk67_37_35
  · exact lpChunk67_37_36
  · exact lpChunk67_37_37
  · exact lpChunk67_37_38
  · exact lpChunk67_37_39
  · exact lpChunk67_37_40
  · exact lpChunk67_37_41
  · exact lpChunk67_37_42
  · exact lpChunk67_37_43
  · exact lpChunk67_37_44
  · exact lpChunk67_37_45
  · exact lpChunk67_37_46
  · exact lpChunk67_37_47
  · exact lpChunk67_37_48
  · exact lpChunk67_37_49
  · exact lpChunk67_37_50
  · exact lpChunk67_37_51
  · exact lpChunk67_37_52
  · exact lpChunk67_37_53
  · exact lpChunk67_37_54
  · exact lpChunk67_37_55
  · exact lpChunk67_37_56
  · exact lpChunk67_37_57
  · exact lpChunk67_37_58
  · exact lpChunk67_37_59
  · exact lpChunk67_37_60
  · exact lpChunk67_37_61
  · exact lpChunk67_37_62
  · exact lpChunk67_37_63
def lpNode67_37 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_37 := .leaf lpCombo67_37
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_37 lpCombo67_37 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_37[j]!)
    (by decide +kernel) lpAll67_37 (by decide +kernel))

#print axioms lpNode67_37

end UnionClosedBoundary.FiniteMask
