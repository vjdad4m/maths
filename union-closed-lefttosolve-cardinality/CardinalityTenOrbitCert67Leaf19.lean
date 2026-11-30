import CardinalityTenOrbitCert67Data
import CardinalityTenOrbitCert67Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_19 : List ℤ := [-1, -2, -3, -7, -2, -8, -6, -11, -2, -6, -6, -7, -7, -7, -6, -5, -1, -6, -6, -7, -6, -7, -6, -4, -5, -5, -5, -3, -5, -3, -4, -3, 0, -6, -6, -7, -7, -7, -7, -4, -4, -5, -5, -3, -5, -4, -3, -2, -5, -5, -5, -3, -5, -3, -4, -2, -3, -4, -2, -1, -4, -2, -2, 0]
private theorem lpChunk67_19_0 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_19_1 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_19_2 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_19_3 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 3 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_19_4 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_19_5 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 5 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_19_6 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 6 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_19_7 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 7 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_19_8 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_19_9 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 9 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_19_10 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 10 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_19_11 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 11 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_19_12 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 12 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_19_13 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 13 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_19_14 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 14 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_19_15 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 15 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_16 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_19_17 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 17 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_19_18 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 18 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_19_19 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 19 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_19_20 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 20 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_19_21 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 21 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_19_22 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 22 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_19_23 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 23 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_19_24 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 24 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_25 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 25 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_26 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 26 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_27 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 27 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_19_28 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 28 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_29 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 29 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_19_30 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 30 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_19_31 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 31 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_19_32 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_19_33 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 33 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_19_34 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 34 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_19_35 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 35 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_19_36 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 36 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_19_37 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 37 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_19_38 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 38 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_19_39 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 39 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_19_40 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_19_41 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 41 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_42 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 42 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_43 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 43 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_19_44 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 44 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_45 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 45 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_19_46 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 46 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_19_47 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 47 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_19_48 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 48 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_49 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 49 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_50 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 50 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_51 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_19_52 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 52 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_19_53 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 53 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_19_54 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 54 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_19_55 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 55 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_19_56 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_19_57 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 57 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_19_58 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 58 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_19_59 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 59 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_19_60 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 60 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_19_61 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 61 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_19_62 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_19_63 : lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 63 = (0:ℤ) := by decide +kernel
private theorem lpAll67_19 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask67 lpCombo67_19 j.val = lpChunkClaim67_19[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_19_0
  · exact lpChunk67_19_1
  · exact lpChunk67_19_2
  · exact lpChunk67_19_3
  · exact lpChunk67_19_4
  · exact lpChunk67_19_5
  · exact lpChunk67_19_6
  · exact lpChunk67_19_7
  · exact lpChunk67_19_8
  · exact lpChunk67_19_9
  · exact lpChunk67_19_10
  · exact lpChunk67_19_11
  · exact lpChunk67_19_12
  · exact lpChunk67_19_13
  · exact lpChunk67_19_14
  · exact lpChunk67_19_15
  · exact lpChunk67_19_16
  · exact lpChunk67_19_17
  · exact lpChunk67_19_18
  · exact lpChunk67_19_19
  · exact lpChunk67_19_20
  · exact lpChunk67_19_21
  · exact lpChunk67_19_22
  · exact lpChunk67_19_23
  · exact lpChunk67_19_24
  · exact lpChunk67_19_25
  · exact lpChunk67_19_26
  · exact lpChunk67_19_27
  · exact lpChunk67_19_28
  · exact lpChunk67_19_29
  · exact lpChunk67_19_30
  · exact lpChunk67_19_31
  · exact lpChunk67_19_32
  · exact lpChunk67_19_33
  · exact lpChunk67_19_34
  · exact lpChunk67_19_35
  · exact lpChunk67_19_36
  · exact lpChunk67_19_37
  · exact lpChunk67_19_38
  · exact lpChunk67_19_39
  · exact lpChunk67_19_40
  · exact lpChunk67_19_41
  · exact lpChunk67_19_42
  · exact lpChunk67_19_43
  · exact lpChunk67_19_44
  · exact lpChunk67_19_45
  · exact lpChunk67_19_46
  · exact lpChunk67_19_47
  · exact lpChunk67_19_48
  · exact lpChunk67_19_49
  · exact lpChunk67_19_50
  · exact lpChunk67_19_51
  · exact lpChunk67_19_52
  · exact lpChunk67_19_53
  · exact lpChunk67_19_54
  · exact lpChunk67_19_55
  · exact lpChunk67_19_56
  · exact lpChunk67_19_57
  · exact lpChunk67_19_58
  · exact lpChunk67_19_59
  · exact lpChunk67_19_60
  · exact lpChunk67_19_61
  · exact lpChunk67_19_62
  · exact lpChunk67_19_63
def lpNode67_19 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_19 := .leaf lpCombo67_19
  (lpPass_from_cached_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_19 lpCombo67_19 tenOrbitSlotMask67 tenOrbitSlotMask67_checked (fun j => lpChunkClaim67_19[j]!)
    (by decide +kernel) lpAll67_19 (by decide +kernel))

#print axioms lpNode67_19

end UnionClosedBoundary.FiniteMask
