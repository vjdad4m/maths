import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_41 : List ℤ := [0, -1, -1, -7, 0, -7, -13, -41, 0, -12, -4, -12, -4, -13, -14, -53, 0, 0, 0, -7, -1, -6, -10, -38, 0, -2, -1, -10, -1, -11, -10, -53, 0, 0, 0, -6, 0, -6, -11, -38, 0, -2, -1, -12, -2, -11, -7, -52, 0, 0, 0, -5, 0, -4, -7, -34, 0, 0, -1, -6, -1, -6, -9, -89]
private theorem lpChunk67_41_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 1 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_41_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 2 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_41_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 3 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_41_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 5 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_41_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 6 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_41_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 7 = (-41:ℤ) := by decide +kernel
private theorem lpChunk67_41_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 9 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_41_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 10 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_41_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 11 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_41_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 12 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_41_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 13 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_41_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 14 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_41_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 15 = (-53:ℤ) := by decide +kernel
private theorem lpChunk67_41_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 19 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_41_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_41_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 21 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_41_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 22 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_41_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 23 = (-38:ℤ) := by decide +kernel
private theorem lpChunk67_41_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_41_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 26 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_41_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 27 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_41_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 28 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_41_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 29 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_41_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 30 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_41_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 31 = (-53:ℤ) := by decide +kernel
private theorem lpChunk67_41_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 35 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_41_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 37 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_41_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 38 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_41_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 39 = (-38:ℤ) := by decide +kernel
private theorem lpChunk67_41_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_41_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 42 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_41_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 43 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_41_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_41_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 45 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_41_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 46 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_41_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 47 = (-52:ℤ) := by decide +kernel
private theorem lpChunk67_41_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 51 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_41_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 53 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_41_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 54 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_41_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 55 = (-34:ℤ) := by decide +kernel
private theorem lpChunk67_41_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_41_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_41_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 59 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_41_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_41_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 61 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_41_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 62 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_41_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 63 = (-89:ℤ) := by decide +kernel
private theorem lpAll67_41 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_41 j.val = lpChunkClaim67_41[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_41_0
  · exact lpChunk67_41_1
  · exact lpChunk67_41_2
  · exact lpChunk67_41_3
  · exact lpChunk67_41_4
  · exact lpChunk67_41_5
  · exact lpChunk67_41_6
  · exact lpChunk67_41_7
  · exact lpChunk67_41_8
  · exact lpChunk67_41_9
  · exact lpChunk67_41_10
  · exact lpChunk67_41_11
  · exact lpChunk67_41_12
  · exact lpChunk67_41_13
  · exact lpChunk67_41_14
  · exact lpChunk67_41_15
  · exact lpChunk67_41_16
  · exact lpChunk67_41_17
  · exact lpChunk67_41_18
  · exact lpChunk67_41_19
  · exact lpChunk67_41_20
  · exact lpChunk67_41_21
  · exact lpChunk67_41_22
  · exact lpChunk67_41_23
  · exact lpChunk67_41_24
  · exact lpChunk67_41_25
  · exact lpChunk67_41_26
  · exact lpChunk67_41_27
  · exact lpChunk67_41_28
  · exact lpChunk67_41_29
  · exact lpChunk67_41_30
  · exact lpChunk67_41_31
  · exact lpChunk67_41_32
  · exact lpChunk67_41_33
  · exact lpChunk67_41_34
  · exact lpChunk67_41_35
  · exact lpChunk67_41_36
  · exact lpChunk67_41_37
  · exact lpChunk67_41_38
  · exact lpChunk67_41_39
  · exact lpChunk67_41_40
  · exact lpChunk67_41_41
  · exact lpChunk67_41_42
  · exact lpChunk67_41_43
  · exact lpChunk67_41_44
  · exact lpChunk67_41_45
  · exact lpChunk67_41_46
  · exact lpChunk67_41_47
  · exact lpChunk67_41_48
  · exact lpChunk67_41_49
  · exact lpChunk67_41_50
  · exact lpChunk67_41_51
  · exact lpChunk67_41_52
  · exact lpChunk67_41_53
  · exact lpChunk67_41_54
  · exact lpChunk67_41_55
  · exact lpChunk67_41_56
  · exact lpChunk67_41_57
  · exact lpChunk67_41_58
  · exact lpChunk67_41_59
  · exact lpChunk67_41_60
  · exact lpChunk67_41_61
  · exact lpChunk67_41_62
  · exact lpChunk67_41_63
def lpNode67_41 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_41 := .leaf lpCombo67_41
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_41 lpCombo67_41 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_41[j]!)
    (by decide +kernel) lpAll67_41 (by decide +kernel))

#print axioms lpNode67_41

end UnionClosedBoundary.FiniteMask
