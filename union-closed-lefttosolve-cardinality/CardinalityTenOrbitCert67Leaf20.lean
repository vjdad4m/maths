import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_20 : List ℤ := [0, -6, -5, -27, 0, -18, -18, -25, 0, 0, 0, -24, 0, -1, -2, -46, 0, -3, -3, -16, 0, -10, -10, -28, 0, 0, 0, -14, 0, 0, 0, -17, 0, -3, -3, -16, 0, -10, -10, -29, 0, 0, 0, -13, 0, 0, 0, -20, 0, 0, 0, -6, 0, -5, -4, -21, 0, 0, 0, -2, 0, 0, 0, -34]
private theorem lpChunk67_20_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 1 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_20_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 2 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_20_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 3 = (-27:ℤ) := by decide +kernel
private theorem lpChunk67_20_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 5 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_20_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 6 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_20_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 7 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_20_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 11 = (-24:ℤ) := by decide +kernel
private theorem lpChunk67_20_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 13 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_20_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_20_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 15 = (-46:ℤ) := by decide +kernel
private theorem lpChunk67_20_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 17 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_20_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 18 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_20_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 19 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_20_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 21 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_20_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 22 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_20_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 23 = (-28:ℤ) := by decide +kernel
private theorem lpChunk67_20_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 27 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_20_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 31 = (-17:ℤ) := by decide +kernel
private theorem lpChunk67_20_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 33 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_20_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_20_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 35 = (-16:ℤ) := by decide +kernel
private theorem lpChunk67_20_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 37 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_20_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 38 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_20_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 39 = (-29:ℤ) := by decide +kernel
private theorem lpChunk67_20_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 43 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_20_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 47 = (-20:ℤ) := by decide +kernel
private theorem lpChunk67_20_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 51 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_20_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 53 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_20_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 54 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_20_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 55 = (-21:ℤ) := by decide +kernel
private theorem lpChunk67_20_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 59 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_20_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_20_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 63 = (-34:ℤ) := by decide +kernel
private theorem lpAll67_20 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_20 j.val = lpChunkClaim67_20[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_20_0
  · exact lpChunk67_20_1
  · exact lpChunk67_20_2
  · exact lpChunk67_20_3
  · exact lpChunk67_20_4
  · exact lpChunk67_20_5
  · exact lpChunk67_20_6
  · exact lpChunk67_20_7
  · exact lpChunk67_20_8
  · exact lpChunk67_20_9
  · exact lpChunk67_20_10
  · exact lpChunk67_20_11
  · exact lpChunk67_20_12
  · exact lpChunk67_20_13
  · exact lpChunk67_20_14
  · exact lpChunk67_20_15
  · exact lpChunk67_20_16
  · exact lpChunk67_20_17
  · exact lpChunk67_20_18
  · exact lpChunk67_20_19
  · exact lpChunk67_20_20
  · exact lpChunk67_20_21
  · exact lpChunk67_20_22
  · exact lpChunk67_20_23
  · exact lpChunk67_20_24
  · exact lpChunk67_20_25
  · exact lpChunk67_20_26
  · exact lpChunk67_20_27
  · exact lpChunk67_20_28
  · exact lpChunk67_20_29
  · exact lpChunk67_20_30
  · exact lpChunk67_20_31
  · exact lpChunk67_20_32
  · exact lpChunk67_20_33
  · exact lpChunk67_20_34
  · exact lpChunk67_20_35
  · exact lpChunk67_20_36
  · exact lpChunk67_20_37
  · exact lpChunk67_20_38
  · exact lpChunk67_20_39
  · exact lpChunk67_20_40
  · exact lpChunk67_20_41
  · exact lpChunk67_20_42
  · exact lpChunk67_20_43
  · exact lpChunk67_20_44
  · exact lpChunk67_20_45
  · exact lpChunk67_20_46
  · exact lpChunk67_20_47
  · exact lpChunk67_20_48
  · exact lpChunk67_20_49
  · exact lpChunk67_20_50
  · exact lpChunk67_20_51
  · exact lpChunk67_20_52
  · exact lpChunk67_20_53
  · exact lpChunk67_20_54
  · exact lpChunk67_20_55
  · exact lpChunk67_20_56
  · exact lpChunk67_20_57
  · exact lpChunk67_20_58
  · exact lpChunk67_20_59
  · exact lpChunk67_20_60
  · exact lpChunk67_20_61
  · exact lpChunk67_20_62
  · exact lpChunk67_20_63
def lpNode67_20 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_20 := .leaf lpCombo67_20
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_20 lpCombo67_20 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_20[j]!)
    (by decide +kernel) lpAll67_20 (by decide +kernel))

#print axioms lpNode67_20

end UnionClosedBoundary.FiniteMask
