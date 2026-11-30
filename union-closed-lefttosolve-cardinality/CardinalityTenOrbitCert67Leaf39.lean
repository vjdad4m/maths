import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_39 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0, 0, -9, -14, -6, -7, -6, -6, -1, 0, -20, -20, -10, -2, -9, -2, -1, 0, -8, -14, -6, -6, -6, -6, -2, 0, -20, -20, -11, -2, -11, -2, -1, 0, -47, -43, -37, -28, -37, -20, -18, -6, -66, -48, -39, -16, -36, -16, -14, -8]
private theorem lpChunk67_39_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_39_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_39_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 16 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_39_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 17 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_39_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 18 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_39_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 19 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_39_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 20 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_39_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 21 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_39_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 22 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_39_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 24 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_39_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 25 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_39_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 26 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_39_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_39_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 28 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_39_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_39_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 30 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_39_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 32 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_39_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 33 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_39_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 34 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_39_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 35 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_39_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 36 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_39_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 37 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_39_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 38 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_39_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 40 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_39_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 41 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_39_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 42 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_39_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 43 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_39_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 44 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_39_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_39_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 46 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_39_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_39_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 48 = (-47:ℤ) := by decide +kernel
private theorem lpChunk67_39_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 49 = (-43:ℤ) := by decide +kernel
private theorem lpChunk67_39_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 50 = (-37:ℤ) := by decide +kernel
private theorem lpChunk67_39_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 51 = (-28:ℤ) := by decide +kernel
private theorem lpChunk67_39_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 52 = (-37:ℤ) := by decide +kernel
private theorem lpChunk67_39_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 53 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_39_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 54 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_39_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 55 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_39_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 56 = (-66:ℤ) := by decide +kernel
private theorem lpChunk67_39_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 57 = (-48:ℤ) := by decide +kernel
private theorem lpChunk67_39_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 58 = (-39:ℤ) := by decide +kernel
private theorem lpChunk67_39_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 59 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_39_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 60 = (-36:ℤ) := by decide +kernel
private theorem lpChunk67_39_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 61 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_39_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 62 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_39_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 63 = (-8:ℤ) := by decide +kernel
private theorem lpAll67_39 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_39 j.val = lpChunkClaim67_39[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_39_0
  · exact lpChunk67_39_1
  · exact lpChunk67_39_2
  · exact lpChunk67_39_3
  · exact lpChunk67_39_4
  · exact lpChunk67_39_5
  · exact lpChunk67_39_6
  · exact lpChunk67_39_7
  · exact lpChunk67_39_8
  · exact lpChunk67_39_9
  · exact lpChunk67_39_10
  · exact lpChunk67_39_11
  · exact lpChunk67_39_12
  · exact lpChunk67_39_13
  · exact lpChunk67_39_14
  · exact lpChunk67_39_15
  · exact lpChunk67_39_16
  · exact lpChunk67_39_17
  · exact lpChunk67_39_18
  · exact lpChunk67_39_19
  · exact lpChunk67_39_20
  · exact lpChunk67_39_21
  · exact lpChunk67_39_22
  · exact lpChunk67_39_23
  · exact lpChunk67_39_24
  · exact lpChunk67_39_25
  · exact lpChunk67_39_26
  · exact lpChunk67_39_27
  · exact lpChunk67_39_28
  · exact lpChunk67_39_29
  · exact lpChunk67_39_30
  · exact lpChunk67_39_31
  · exact lpChunk67_39_32
  · exact lpChunk67_39_33
  · exact lpChunk67_39_34
  · exact lpChunk67_39_35
  · exact lpChunk67_39_36
  · exact lpChunk67_39_37
  · exact lpChunk67_39_38
  · exact lpChunk67_39_39
  · exact lpChunk67_39_40
  · exact lpChunk67_39_41
  · exact lpChunk67_39_42
  · exact lpChunk67_39_43
  · exact lpChunk67_39_44
  · exact lpChunk67_39_45
  · exact lpChunk67_39_46
  · exact lpChunk67_39_47
  · exact lpChunk67_39_48
  · exact lpChunk67_39_49
  · exact lpChunk67_39_50
  · exact lpChunk67_39_51
  · exact lpChunk67_39_52
  · exact lpChunk67_39_53
  · exact lpChunk67_39_54
  · exact lpChunk67_39_55
  · exact lpChunk67_39_56
  · exact lpChunk67_39_57
  · exact lpChunk67_39_58
  · exact lpChunk67_39_59
  · exact lpChunk67_39_60
  · exact lpChunk67_39_61
  · exact lpChunk67_39_62
  · exact lpChunk67_39_63
def lpNode67_39 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_39 := .leaf lpCombo67_39
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_39 lpCombo67_39 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_39[j]!)
    (by decide +kernel) lpAll67_39 (by decide +kernel))

#print axioms lpNode67_39

end UnionClosedBoundary.FiniteMask
