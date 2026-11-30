import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_40 : List ℤ := [0, 0, -2, -1, -1, 0, -5, -1, -1, 0, -4, 0, -4, 0, -9, -6, -1, 0, -4, 0, -4, 0, -6, -6, -4, -2, -6, -6, -5, -6, -5, -13, -1, 0, -1, 0, -2, 0, -4, -2, -1, 0, -4, 0, -4, 0, -5, -7, -1, 0, -4, 0, -5, 0, -6, -5, -4, -2, -5, -5, -5, -6, -3, -18]
private theorem lpChunk67_40_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_40_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 3 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_40_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 4 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_40_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 6 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_40_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 7 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_40_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_40_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 10 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_40_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 12 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_40_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 14 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_40_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 15 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_40_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_40_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 18 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_40_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 20 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_40_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 22 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_40_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 23 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_40_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_40_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_40_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 26 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_40_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 27 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_40_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 28 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_40_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 29 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_40_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 30 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_40_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 31 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_40_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_40_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 34 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_40_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_40_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 38 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_40_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 39 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_40_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 40 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_40_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 42 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_40_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 44 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_40_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 46 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_40_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 47 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_40_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 48 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_40_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 50 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_40_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 52 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_40_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_40_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 54 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_40_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 55 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_40_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 56 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_40_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 57 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_40_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 58 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_40_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_40_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 60 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_40_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 61 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_40_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 62 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_40_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 63 = (-18:ℤ) := by decide +kernel
private theorem lpAll67_40 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_40 j.val = lpChunkClaim67_40[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_40_0
  · exact lpChunk67_40_1
  · exact lpChunk67_40_2
  · exact lpChunk67_40_3
  · exact lpChunk67_40_4
  · exact lpChunk67_40_5
  · exact lpChunk67_40_6
  · exact lpChunk67_40_7
  · exact lpChunk67_40_8
  · exact lpChunk67_40_9
  · exact lpChunk67_40_10
  · exact lpChunk67_40_11
  · exact lpChunk67_40_12
  · exact lpChunk67_40_13
  · exact lpChunk67_40_14
  · exact lpChunk67_40_15
  · exact lpChunk67_40_16
  · exact lpChunk67_40_17
  · exact lpChunk67_40_18
  · exact lpChunk67_40_19
  · exact lpChunk67_40_20
  · exact lpChunk67_40_21
  · exact lpChunk67_40_22
  · exact lpChunk67_40_23
  · exact lpChunk67_40_24
  · exact lpChunk67_40_25
  · exact lpChunk67_40_26
  · exact lpChunk67_40_27
  · exact lpChunk67_40_28
  · exact lpChunk67_40_29
  · exact lpChunk67_40_30
  · exact lpChunk67_40_31
  · exact lpChunk67_40_32
  · exact lpChunk67_40_33
  · exact lpChunk67_40_34
  · exact lpChunk67_40_35
  · exact lpChunk67_40_36
  · exact lpChunk67_40_37
  · exact lpChunk67_40_38
  · exact lpChunk67_40_39
  · exact lpChunk67_40_40
  · exact lpChunk67_40_41
  · exact lpChunk67_40_42
  · exact lpChunk67_40_43
  · exact lpChunk67_40_44
  · exact lpChunk67_40_45
  · exact lpChunk67_40_46
  · exact lpChunk67_40_47
  · exact lpChunk67_40_48
  · exact lpChunk67_40_49
  · exact lpChunk67_40_50
  · exact lpChunk67_40_51
  · exact lpChunk67_40_52
  · exact lpChunk67_40_53
  · exact lpChunk67_40_54
  · exact lpChunk67_40_55
  · exact lpChunk67_40_56
  · exact lpChunk67_40_57
  · exact lpChunk67_40_58
  · exact lpChunk67_40_59
  · exact lpChunk67_40_60
  · exact lpChunk67_40_61
  · exact lpChunk67_40_62
  · exact lpChunk67_40_63
def lpNode67_40 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_40 := .leaf lpCombo67_40
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_40 lpCombo67_40 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_40[j]!)
    (by decide +kernel) lpAll67_40 (by decide +kernel))

#print axioms lpNode67_40

end UnionClosedBoundary.FiniteMask
