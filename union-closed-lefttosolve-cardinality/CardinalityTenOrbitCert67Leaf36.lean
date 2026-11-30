import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_36 : List ℤ := [0, 0, 0, -1, 0, -1, -6, -10, 0, 0, -2, -2, -2, -2, -11, -5, 0, 0, -2, -2, -2, -2, -8, -4, 0, -1, -2, -1, -2, -2, -10, -13, 0, -1, -7, -4, -7, -4, -11, -10, -2, -1, -6, -5, -6, -5, -15, -14, -2, -1, -6, -8, -8, -5, -15, -11, -4, -6, -9, -13, -9, -13, -3, -66]
private theorem lpChunk67_36_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_36_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_36_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_36_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 3 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_36_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_36_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 5 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_36_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 6 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_36_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 7 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_36_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_36_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_36_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 10 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 11 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 13 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 14 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_36_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 15 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_36_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_36_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_36_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 18 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 19 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 21 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 22 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_36_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 23 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_36_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_36_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 25 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_36_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 26 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 27 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_36_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 28 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 30 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_36_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 31 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_36_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_36_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 33 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_36_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 34 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_36_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 35 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_36_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 36 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_36_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 37 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_36_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 38 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_36_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 39 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_36_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 40 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 41 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_36_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 42 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_36_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 43 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_36_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 44 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_36_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 45 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_36_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 46 = (-15:ℤ) := by decide +kernel
private theorem lpChunk67_36_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 47 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_36_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 48 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_36_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 49 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_36_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 50 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_36_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 51 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_36_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 52 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_36_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 53 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_36_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 54 = (-15:ℤ) := by decide +kernel
private theorem lpChunk67_36_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 55 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_36_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 56 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_36_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 57 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_36_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 58 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_36_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 59 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_36_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 60 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_36_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 61 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_36_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 62 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_36_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 63 = (-66:ℤ) := by decide +kernel
private theorem lpAll67_36 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_36 j.val = lpChunkClaim67_36[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_36_0
  · exact lpChunk67_36_1
  · exact lpChunk67_36_2
  · exact lpChunk67_36_3
  · exact lpChunk67_36_4
  · exact lpChunk67_36_5
  · exact lpChunk67_36_6
  · exact lpChunk67_36_7
  · exact lpChunk67_36_8
  · exact lpChunk67_36_9
  · exact lpChunk67_36_10
  · exact lpChunk67_36_11
  · exact lpChunk67_36_12
  · exact lpChunk67_36_13
  · exact lpChunk67_36_14
  · exact lpChunk67_36_15
  · exact lpChunk67_36_16
  · exact lpChunk67_36_17
  · exact lpChunk67_36_18
  · exact lpChunk67_36_19
  · exact lpChunk67_36_20
  · exact lpChunk67_36_21
  · exact lpChunk67_36_22
  · exact lpChunk67_36_23
  · exact lpChunk67_36_24
  · exact lpChunk67_36_25
  · exact lpChunk67_36_26
  · exact lpChunk67_36_27
  · exact lpChunk67_36_28
  · exact lpChunk67_36_29
  · exact lpChunk67_36_30
  · exact lpChunk67_36_31
  · exact lpChunk67_36_32
  · exact lpChunk67_36_33
  · exact lpChunk67_36_34
  · exact lpChunk67_36_35
  · exact lpChunk67_36_36
  · exact lpChunk67_36_37
  · exact lpChunk67_36_38
  · exact lpChunk67_36_39
  · exact lpChunk67_36_40
  · exact lpChunk67_36_41
  · exact lpChunk67_36_42
  · exact lpChunk67_36_43
  · exact lpChunk67_36_44
  · exact lpChunk67_36_45
  · exact lpChunk67_36_46
  · exact lpChunk67_36_47
  · exact lpChunk67_36_48
  · exact lpChunk67_36_49
  · exact lpChunk67_36_50
  · exact lpChunk67_36_51
  · exact lpChunk67_36_52
  · exact lpChunk67_36_53
  · exact lpChunk67_36_54
  · exact lpChunk67_36_55
  · exact lpChunk67_36_56
  · exact lpChunk67_36_57
  · exact lpChunk67_36_58
  · exact lpChunk67_36_59
  · exact lpChunk67_36_60
  · exact lpChunk67_36_61
  · exact lpChunk67_36_62
  · exact lpChunk67_36_63
def lpNode67_36 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_36 := .leaf lpCombo67_36
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_36 lpCombo67_36 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_36[j]!)
    (by decide +kernel) lpAll67_36 (by decide +kernel))

#print axioms lpNode67_36

end UnionClosedBoundary.FiniteMask
