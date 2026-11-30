import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_34 : List ℤ := [-8, -20, -20, -17, -21, -10, -11, -10, -20, -19, -19, -2, -20, -3, -2, -4, -22, -19, -19, -2, -19, -2, -2, -3, -20, -6, -6, 0, -6, 0, 0, -2, -20, -19, -19, -2, -19, -9, -2, -5, -20, -13, -6, 0, -6, 0, 0, -2, -20, -6, -6, 0, -6, 0, 0, -2, -12, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk67_34_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 0 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_34_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 1 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_34_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 2 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_34_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 3 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_34_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 4 = (-21:ℤ) := by decide +kernel
private theorem lpChunk67_34_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 5 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_34_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 6 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_34_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 7 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_34_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 8 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_34_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 9 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_34_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 10 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_34_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 11 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_34_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 12 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_34_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 13 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_34_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_34_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 15 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_34_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 16 = (-22:ℤ) := by decide +kernel
private theorem lpChunk67_34_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 17 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_34_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 18 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_34_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 19 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_34_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 20 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_34_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 21 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_34_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 22 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_34_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 23 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_34_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 24 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_34_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 25 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_34_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 26 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_34_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 28 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_34_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 31 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_34_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 32 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_34_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 33 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_34_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 34 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_34_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 35 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_34_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 36 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_34_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 37 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_34_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 38 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_34_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 39 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_34_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 40 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_34_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 41 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_34_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 42 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_34_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 44 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_34_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 47 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_34_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 48 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_34_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 49 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_34_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 50 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_34_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 52 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_34_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 55 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_34_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 56 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_34_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_34_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 63 = (0:ℤ) := by decide +kernel
private theorem lpAll67_34 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_34 j.val = lpChunkClaim67_34[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_34_0
  · exact lpChunk67_34_1
  · exact lpChunk67_34_2
  · exact lpChunk67_34_3
  · exact lpChunk67_34_4
  · exact lpChunk67_34_5
  · exact lpChunk67_34_6
  · exact lpChunk67_34_7
  · exact lpChunk67_34_8
  · exact lpChunk67_34_9
  · exact lpChunk67_34_10
  · exact lpChunk67_34_11
  · exact lpChunk67_34_12
  · exact lpChunk67_34_13
  · exact lpChunk67_34_14
  · exact lpChunk67_34_15
  · exact lpChunk67_34_16
  · exact lpChunk67_34_17
  · exact lpChunk67_34_18
  · exact lpChunk67_34_19
  · exact lpChunk67_34_20
  · exact lpChunk67_34_21
  · exact lpChunk67_34_22
  · exact lpChunk67_34_23
  · exact lpChunk67_34_24
  · exact lpChunk67_34_25
  · exact lpChunk67_34_26
  · exact lpChunk67_34_27
  · exact lpChunk67_34_28
  · exact lpChunk67_34_29
  · exact lpChunk67_34_30
  · exact lpChunk67_34_31
  · exact lpChunk67_34_32
  · exact lpChunk67_34_33
  · exact lpChunk67_34_34
  · exact lpChunk67_34_35
  · exact lpChunk67_34_36
  · exact lpChunk67_34_37
  · exact lpChunk67_34_38
  · exact lpChunk67_34_39
  · exact lpChunk67_34_40
  · exact lpChunk67_34_41
  · exact lpChunk67_34_42
  · exact lpChunk67_34_43
  · exact lpChunk67_34_44
  · exact lpChunk67_34_45
  · exact lpChunk67_34_46
  · exact lpChunk67_34_47
  · exact lpChunk67_34_48
  · exact lpChunk67_34_49
  · exact lpChunk67_34_50
  · exact lpChunk67_34_51
  · exact lpChunk67_34_52
  · exact lpChunk67_34_53
  · exact lpChunk67_34_54
  · exact lpChunk67_34_55
  · exact lpChunk67_34_56
  · exact lpChunk67_34_57
  · exact lpChunk67_34_58
  · exact lpChunk67_34_59
  · exact lpChunk67_34_60
  · exact lpChunk67_34_61
  · exact lpChunk67_34_62
  · exact lpChunk67_34_63
def lpNode67_34 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_34 := .leaf lpCombo67_34
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_34 lpCombo67_34 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_34[j]!)
    (by decide +kernel) lpAll67_34 (by decide +kernel))

#print axioms lpNode67_34

end UnionClosedBoundary.FiniteMask
