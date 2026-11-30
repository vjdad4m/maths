import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_35 : List ℤ := [-2, -6, -6, -13, -6, -13, -13, -23, 0, -1, -1, 0, -1, 0, -4, -4, 0, -1, -1, 0, -1, 0, -4, -5, 0, 0, 0, 0, 0, 0, 0, -2, -12, -27, -27, -41, -25, -41, -40, -58, -6, -7, -12, -6, -12, -8, -18, -15, -5, -7, -12, 0, -12, 0, -18, -19, -1, -5, 0, -4, -2, -5, 0, -21]
private theorem lpChunk67_35_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_35_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 1 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_35_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 2 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_35_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 3 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_35_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 4 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_35_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 5 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_35_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 6 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_35_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 7 = (-23:ℤ) := by decide +kernel
private theorem lpChunk67_35_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 9 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_35_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 10 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_35_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 12 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_35_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 14 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_35_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 15 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_35_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 17 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_35_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_35_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_35_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 22 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_35_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 23 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_35_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 31 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_35_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 32 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_35_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 33 = (-27:ℤ) := by decide +kernel
private theorem lpChunk67_35_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 34 = (-27:ℤ) := by decide +kernel
private theorem lpChunk67_35_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 35 = (-41:ℤ) := by decide +kernel
private theorem lpChunk67_35_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 36 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_35_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 37 = (-41:ℤ) := by decide +kernel
private theorem lpChunk67_35_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 38 = (-40:ℤ) := by decide +kernel
private theorem lpChunk67_35_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 39 = (-58:ℤ) := by decide +kernel
private theorem lpChunk67_35_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 40 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_35_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 41 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_35_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 42 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_35_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 43 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_35_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 44 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_35_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 45 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_35_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 46 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_35_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 47 = (-15:ℤ) := by decide +kernel
private theorem lpChunk67_35_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 48 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_35_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 49 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_35_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 50 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_35_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 52 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_35_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 54 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_35_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 55 = (-19:ℤ) := by decide +kernel
private theorem lpChunk67_35_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_35_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 57 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_35_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 59 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_35_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 60 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_35_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 61 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_35_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_35_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 63 = (-21:ℤ) := by decide +kernel
private theorem lpAll67_35 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_35 j.val = lpChunkClaim67_35[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_35_0
  · exact lpChunk67_35_1
  · exact lpChunk67_35_2
  · exact lpChunk67_35_3
  · exact lpChunk67_35_4
  · exact lpChunk67_35_5
  · exact lpChunk67_35_6
  · exact lpChunk67_35_7
  · exact lpChunk67_35_8
  · exact lpChunk67_35_9
  · exact lpChunk67_35_10
  · exact lpChunk67_35_11
  · exact lpChunk67_35_12
  · exact lpChunk67_35_13
  · exact lpChunk67_35_14
  · exact lpChunk67_35_15
  · exact lpChunk67_35_16
  · exact lpChunk67_35_17
  · exact lpChunk67_35_18
  · exact lpChunk67_35_19
  · exact lpChunk67_35_20
  · exact lpChunk67_35_21
  · exact lpChunk67_35_22
  · exact lpChunk67_35_23
  · exact lpChunk67_35_24
  · exact lpChunk67_35_25
  · exact lpChunk67_35_26
  · exact lpChunk67_35_27
  · exact lpChunk67_35_28
  · exact lpChunk67_35_29
  · exact lpChunk67_35_30
  · exact lpChunk67_35_31
  · exact lpChunk67_35_32
  · exact lpChunk67_35_33
  · exact lpChunk67_35_34
  · exact lpChunk67_35_35
  · exact lpChunk67_35_36
  · exact lpChunk67_35_37
  · exact lpChunk67_35_38
  · exact lpChunk67_35_39
  · exact lpChunk67_35_40
  · exact lpChunk67_35_41
  · exact lpChunk67_35_42
  · exact lpChunk67_35_43
  · exact lpChunk67_35_44
  · exact lpChunk67_35_45
  · exact lpChunk67_35_46
  · exact lpChunk67_35_47
  · exact lpChunk67_35_48
  · exact lpChunk67_35_49
  · exact lpChunk67_35_50
  · exact lpChunk67_35_51
  · exact lpChunk67_35_52
  · exact lpChunk67_35_53
  · exact lpChunk67_35_54
  · exact lpChunk67_35_55
  · exact lpChunk67_35_56
  · exact lpChunk67_35_57
  · exact lpChunk67_35_58
  · exact lpChunk67_35_59
  · exact lpChunk67_35_60
  · exact lpChunk67_35_61
  · exact lpChunk67_35_62
  · exact lpChunk67_35_63
def lpNode67_35 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_35 := .leaf lpCombo67_35
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_35 lpCombo67_35 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_35[j]!)
    (by decide +kernel) lpAll67_35 (by decide +kernel))

#print axioms lpNode67_35

end UnionClosedBoundary.FiniteMask
