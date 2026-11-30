import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_38 : List ℤ := [-9, -25, -24, -21, -25, -24, -22, -23, -20, -26, -25, -3, -21, -13, -11, -4, -20, -26, -25, -8, -22, -8, -13, -4, -19, -5, -6, -5, -4, 0, -1, 0, -18, -19, -18, -5, -17, -5, -11, -2, -14, -6, -3, 0, -5, 0, 0, 0, -14, -6, -3, 0, -5, 0, -1, 0, -2, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk67_38_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 0 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_38_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 1 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_38_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 2 = (-24:ℤ) := by decide +kernel
private theorem lpChunk67_38_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 3 = (-21:ℤ) := by decide +kernel
private theorem lpChunk67_38_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 4 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_38_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 5 = (-24:ℤ) := by decide +kernel
private theorem lpChunk67_38_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 6 = (-22:ℤ) := by decide +kernel
private theorem lpChunk67_38_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 7 = (-23:ℤ) := by decide +kernel
private theorem lpChunk67_38_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 8 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_38_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 9 = (-26:ℤ) := by decide +kernel
private theorem lpChunk67_38_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 10 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_38_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 11 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_38_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 12 = (-21:ℤ) := by decide +kernel
private theorem lpChunk67_38_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 13 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_38_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 14 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_38_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 15 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_38_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 16 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_38_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 17 = (-26:ℤ) := by decide +kernel
private theorem lpChunk67_38_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 18 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_38_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 19 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_38_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 20 = (-22:ℤ) := by decide +kernel
private theorem lpChunk67_38_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 21 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_38_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 22 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_38_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 23 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_38_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 24 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_38_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 25 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_38_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 26 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_38_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 27 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_38_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 28 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_38_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 30 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_38_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 32 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_38_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 33 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_38_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 34 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_38_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 35 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_38_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 36 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_38_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 37 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_38_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 38 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_38_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 39 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_38_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 40 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_38_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 41 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_38_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 42 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_38_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 44 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_38_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 48 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_38_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 49 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_38_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_38_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 52 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_38_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 54 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_38_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_38_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_38_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 63 = (0:ℤ) := by decide +kernel
private theorem lpAll67_38 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_38 j.val = lpChunkClaim67_38[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_38_0
  · exact lpChunk67_38_1
  · exact lpChunk67_38_2
  · exact lpChunk67_38_3
  · exact lpChunk67_38_4
  · exact lpChunk67_38_5
  · exact lpChunk67_38_6
  · exact lpChunk67_38_7
  · exact lpChunk67_38_8
  · exact lpChunk67_38_9
  · exact lpChunk67_38_10
  · exact lpChunk67_38_11
  · exact lpChunk67_38_12
  · exact lpChunk67_38_13
  · exact lpChunk67_38_14
  · exact lpChunk67_38_15
  · exact lpChunk67_38_16
  · exact lpChunk67_38_17
  · exact lpChunk67_38_18
  · exact lpChunk67_38_19
  · exact lpChunk67_38_20
  · exact lpChunk67_38_21
  · exact lpChunk67_38_22
  · exact lpChunk67_38_23
  · exact lpChunk67_38_24
  · exact lpChunk67_38_25
  · exact lpChunk67_38_26
  · exact lpChunk67_38_27
  · exact lpChunk67_38_28
  · exact lpChunk67_38_29
  · exact lpChunk67_38_30
  · exact lpChunk67_38_31
  · exact lpChunk67_38_32
  · exact lpChunk67_38_33
  · exact lpChunk67_38_34
  · exact lpChunk67_38_35
  · exact lpChunk67_38_36
  · exact lpChunk67_38_37
  · exact lpChunk67_38_38
  · exact lpChunk67_38_39
  · exact lpChunk67_38_40
  · exact lpChunk67_38_41
  · exact lpChunk67_38_42
  · exact lpChunk67_38_43
  · exact lpChunk67_38_44
  · exact lpChunk67_38_45
  · exact lpChunk67_38_46
  · exact lpChunk67_38_47
  · exact lpChunk67_38_48
  · exact lpChunk67_38_49
  · exact lpChunk67_38_50
  · exact lpChunk67_38_51
  · exact lpChunk67_38_52
  · exact lpChunk67_38_53
  · exact lpChunk67_38_54
  · exact lpChunk67_38_55
  · exact lpChunk67_38_56
  · exact lpChunk67_38_57
  · exact lpChunk67_38_58
  · exact lpChunk67_38_59
  · exact lpChunk67_38_60
  · exact lpChunk67_38_61
  · exact lpChunk67_38_62
  · exact lpChunk67_38_63
def lpNode67_38 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_38 := .leaf lpCombo67_38
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_38 lpCombo67_38 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_38[j]!)
    (by decide +kernel) lpAll67_38 (by decide +kernel))

#print axioms lpNode67_38

end UnionClosedBoundary.FiniteMask
