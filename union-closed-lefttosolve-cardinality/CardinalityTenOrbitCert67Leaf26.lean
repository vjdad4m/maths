import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_26 : List ℤ := [-8, -20, -15, -17, -15, -17, -9, -6, -23, -48, -17, -22, -18, -22, -3, 0, -19, -30, -14, -8, -14, -8, -1, 0, -28, -32, -6, -5, -7, -5, 0, 0, -18, -30, -14, -8, -14, -7, -1, 0, -25, -32, -6, -6, -7, -6, 0, 0, -20, -18, -6, -2, -5, -2, 0, 0, -15, -14, 0, 0, 0, 0, 0, 0]
private theorem lpChunk67_26_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 0 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_26_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 1 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_26_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 2 = (-15:ℤ) := by decide +kernel
private theorem lpChunk67_26_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 3 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_26_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 4 = (-15:ℤ) := by decide +kernel
private theorem lpChunk67_26_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 5 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_26_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 6 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_26_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 7 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_26_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 8 = (-23:ℤ) := by decide +kernel
private theorem lpChunk67_26_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 9 = (-48:ℤ) := by decide +kernel
private theorem lpChunk67_26_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 10 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_26_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 11 = (-22:ℤ) := by decide +kernel
private theorem lpChunk67_26_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 12 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_26_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 13 = (-22:ℤ) := by decide +kernel
private theorem lpChunk67_26_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 14 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_26_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 16 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_26_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 17 = (-30:ℤ) := by decide +kernel
private theorem lpChunk67_26_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 18 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_26_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 19 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_26_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 20 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_26_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 21 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_26_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 22 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_26_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 24 = (-28:ℤ) := by decide +kernel
private theorem lpChunk67_26_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 25 = (-32:ℤ) := by decide +kernel
private theorem lpChunk67_26_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 26 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_26_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 27 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_26_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 28 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_26_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 29 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_26_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 32 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_26_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 33 = (-30:ℤ) := by decide +kernel
private theorem lpChunk67_26_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 34 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_26_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 35 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_26_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 36 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_26_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 37 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_26_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 38 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_26_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 40 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_26_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 41 = (-32:ℤ) := by decide +kernel
private theorem lpChunk67_26_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 42 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_26_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 43 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_26_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 44 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_26_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 45 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_26_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 48 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_26_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 49 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_26_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 50 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_26_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_26_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 52 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_26_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_26_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 56 = (-15:ℤ) := by decide +kernel
private theorem lpChunk67_26_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 57 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_26_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_26_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 63 = (0:ℤ) := by decide +kernel
private theorem lpAll67_26 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_26 j.val = lpChunkClaim67_26[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_26_0
  · exact lpChunk67_26_1
  · exact lpChunk67_26_2
  · exact lpChunk67_26_3
  · exact lpChunk67_26_4
  · exact lpChunk67_26_5
  · exact lpChunk67_26_6
  · exact lpChunk67_26_7
  · exact lpChunk67_26_8
  · exact lpChunk67_26_9
  · exact lpChunk67_26_10
  · exact lpChunk67_26_11
  · exact lpChunk67_26_12
  · exact lpChunk67_26_13
  · exact lpChunk67_26_14
  · exact lpChunk67_26_15
  · exact lpChunk67_26_16
  · exact lpChunk67_26_17
  · exact lpChunk67_26_18
  · exact lpChunk67_26_19
  · exact lpChunk67_26_20
  · exact lpChunk67_26_21
  · exact lpChunk67_26_22
  · exact lpChunk67_26_23
  · exact lpChunk67_26_24
  · exact lpChunk67_26_25
  · exact lpChunk67_26_26
  · exact lpChunk67_26_27
  · exact lpChunk67_26_28
  · exact lpChunk67_26_29
  · exact lpChunk67_26_30
  · exact lpChunk67_26_31
  · exact lpChunk67_26_32
  · exact lpChunk67_26_33
  · exact lpChunk67_26_34
  · exact lpChunk67_26_35
  · exact lpChunk67_26_36
  · exact lpChunk67_26_37
  · exact lpChunk67_26_38
  · exact lpChunk67_26_39
  · exact lpChunk67_26_40
  · exact lpChunk67_26_41
  · exact lpChunk67_26_42
  · exact lpChunk67_26_43
  · exact lpChunk67_26_44
  · exact lpChunk67_26_45
  · exact lpChunk67_26_46
  · exact lpChunk67_26_47
  · exact lpChunk67_26_48
  · exact lpChunk67_26_49
  · exact lpChunk67_26_50
  · exact lpChunk67_26_51
  · exact lpChunk67_26_52
  · exact lpChunk67_26_53
  · exact lpChunk67_26_54
  · exact lpChunk67_26_55
  · exact lpChunk67_26_56
  · exact lpChunk67_26_57
  · exact lpChunk67_26_58
  · exact lpChunk67_26_59
  · exact lpChunk67_26_60
  · exact lpChunk67_26_61
  · exact lpChunk67_26_62
  · exact lpChunk67_26_63
def lpNode67_26 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_26 := .leaf lpCombo67_26
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_26 lpCombo67_26 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_26[j]!)
    (by decide +kernel) lpAll67_26 (by decide +kernel))

#print axioms lpNode67_26

end UnionClosedBoundary.FiniteMask
