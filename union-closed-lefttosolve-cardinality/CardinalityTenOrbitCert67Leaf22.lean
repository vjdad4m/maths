import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_22 : List ℤ := [-5, -23, -24, -42, -4, -9, -9, -33, -14, -25, -36, -42, 0, -8, 0, -32, -3, -16, -16, -16, 0, 0, 0, -13, -4, -8, -4, -25, 0, 0, 0, -17, -3, -16, -15, -16, 0, 0, 0, -13, -4, -4, -4, -22, 0, 0, 0, -17, 0, -3, 0, -3, 0, 0, 0, -4, 0, 0, 0, -16, 0, 0, 0, -11]
private theorem lpChunk67_22_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 0 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_22_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 1 = (-23:ℤ) := by decide +kernel
private theorem lpChunk67_22_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 2 = (-24:ℤ) := by decide +kernel
private theorem lpChunk67_22_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 3 = (-42:ℤ) := by decide +kernel
private theorem lpChunk67_22_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_22_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 5 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_22_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 6 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_22_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 7 = (-33:ℤ) := by decide +kernel
private theorem lpChunk67_22_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 8 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_22_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 9 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_22_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 10 = (-36:ℤ) := by decide +kernel
private theorem lpChunk67_22_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 11 = (-42:ℤ) := by decide +kernel
private theorem lpChunk67_22_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 13 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_22_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 15 = (-32:ℤ) := by decide +kernel
private theorem lpChunk67_22_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 16 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_22_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 17 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_22_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 18 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_22_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 19 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_22_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 23 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_22_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_22_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 25 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_22_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 26 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_22_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 27 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_22_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 31 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_22_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 32 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_22_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 33 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_22_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 34 = (-15:ℤ) := by decide +kernel
private theorem lpChunk67_22_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 35 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_22_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 39 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_22_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_22_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 41 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_22_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 42 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_22_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 43 = (-22:ℤ) := by decide +kernel
private theorem lpChunk67_22_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 47 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_22_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_22_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_22_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 55 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_22_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 59 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_22_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_22_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 63 = (-11:ℤ) := by decide +kernel
private theorem lpAll67_22 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_22 j.val = lpChunkClaim67_22[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_22_0
  · exact lpChunk67_22_1
  · exact lpChunk67_22_2
  · exact lpChunk67_22_3
  · exact lpChunk67_22_4
  · exact lpChunk67_22_5
  · exact lpChunk67_22_6
  · exact lpChunk67_22_7
  · exact lpChunk67_22_8
  · exact lpChunk67_22_9
  · exact lpChunk67_22_10
  · exact lpChunk67_22_11
  · exact lpChunk67_22_12
  · exact lpChunk67_22_13
  · exact lpChunk67_22_14
  · exact lpChunk67_22_15
  · exact lpChunk67_22_16
  · exact lpChunk67_22_17
  · exact lpChunk67_22_18
  · exact lpChunk67_22_19
  · exact lpChunk67_22_20
  · exact lpChunk67_22_21
  · exact lpChunk67_22_22
  · exact lpChunk67_22_23
  · exact lpChunk67_22_24
  · exact lpChunk67_22_25
  · exact lpChunk67_22_26
  · exact lpChunk67_22_27
  · exact lpChunk67_22_28
  · exact lpChunk67_22_29
  · exact lpChunk67_22_30
  · exact lpChunk67_22_31
  · exact lpChunk67_22_32
  · exact lpChunk67_22_33
  · exact lpChunk67_22_34
  · exact lpChunk67_22_35
  · exact lpChunk67_22_36
  · exact lpChunk67_22_37
  · exact lpChunk67_22_38
  · exact lpChunk67_22_39
  · exact lpChunk67_22_40
  · exact lpChunk67_22_41
  · exact lpChunk67_22_42
  · exact lpChunk67_22_43
  · exact lpChunk67_22_44
  · exact lpChunk67_22_45
  · exact lpChunk67_22_46
  · exact lpChunk67_22_47
  · exact lpChunk67_22_48
  · exact lpChunk67_22_49
  · exact lpChunk67_22_50
  · exact lpChunk67_22_51
  · exact lpChunk67_22_52
  · exact lpChunk67_22_53
  · exact lpChunk67_22_54
  · exact lpChunk67_22_55
  · exact lpChunk67_22_56
  · exact lpChunk67_22_57
  · exact lpChunk67_22_58
  · exact lpChunk67_22_59
  · exact lpChunk67_22_60
  · exact lpChunk67_22_61
  · exact lpChunk67_22_62
  · exact lpChunk67_22_63
def lpNode67_22 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_22 := .leaf lpCombo67_22
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_22 lpCombo67_22 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_22[j]!)
    (by decide +kernel) lpAll67_22 (by decide +kernel))

#print axioms lpNode67_22

end UnionClosedBoundary.FiniteMask
