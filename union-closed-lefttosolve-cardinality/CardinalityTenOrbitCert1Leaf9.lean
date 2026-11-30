import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitCert1Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim1_9 : List ℤ := [-15, -59, -12, -39, -11, -39, -1, -7, -12, -39, -1, -7, -1, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -52, -76, -27, -46, -27, -40, -6, -3, -27, -45, -6, -4, -6, -3, 0, 0, -85, -110, -36, -60, -36, -60, -6, -5, -44, -60, -6, -5, -6, -5, 0, 0]
private theorem lpChunk1_9_0 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 0 = (-15:ℤ) := by decide +kernel
private theorem lpChunk1_9_1 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 1 = (-59:ℤ) := by decide +kernel
private theorem lpChunk1_9_2 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 2 = (-12:ℤ) := by decide +kernel
private theorem lpChunk1_9_3 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 3 = (-39:ℤ) := by decide +kernel
private theorem lpChunk1_9_4 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 4 = (-11:ℤ) := by decide +kernel
private theorem lpChunk1_9_5 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 5 = (-39:ℤ) := by decide +kernel
private theorem lpChunk1_9_6 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 6 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_9_7 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 7 = (-7:ℤ) := by decide +kernel
private theorem lpChunk1_9_8 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 8 = (-12:ℤ) := by decide +kernel
private theorem lpChunk1_9_9 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 9 = (-39:ℤ) := by decide +kernel
private theorem lpChunk1_9_10 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 10 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_9_11 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 11 = (-7:ℤ) := by decide +kernel
private theorem lpChunk1_9_12 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 12 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_9_13 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 13 = (-7:ℤ) := by decide +kernel
private theorem lpChunk1_9_14 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_15 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_16 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_17 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_18 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_19 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_20 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_21 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_22 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_23 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_24 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_25 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_26 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_27 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_28 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_29 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_30 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_31 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_32 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 32 = (-52:ℤ) := by decide +kernel
private theorem lpChunk1_9_33 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 33 = (-76:ℤ) := by decide +kernel
private theorem lpChunk1_9_34 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 34 = (-27:ℤ) := by decide +kernel
private theorem lpChunk1_9_35 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 35 = (-46:ℤ) := by decide +kernel
private theorem lpChunk1_9_36 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 36 = (-27:ℤ) := by decide +kernel
private theorem lpChunk1_9_37 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 37 = (-40:ℤ) := by decide +kernel
private theorem lpChunk1_9_38 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 38 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_9_39 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 39 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_9_40 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 40 = (-27:ℤ) := by decide +kernel
private theorem lpChunk1_9_41 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 41 = (-45:ℤ) := by decide +kernel
private theorem lpChunk1_9_42 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 42 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_9_43 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 43 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_9_44 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 44 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_9_45 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 45 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_9_46 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_47 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_48 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 48 = (-85:ℤ) := by decide +kernel
private theorem lpChunk1_9_49 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 49 = (-110:ℤ) := by decide +kernel
private theorem lpChunk1_9_50 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 50 = (-36:ℤ) := by decide +kernel
private theorem lpChunk1_9_51 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 51 = (-60:ℤ) := by decide +kernel
private theorem lpChunk1_9_52 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 52 = (-36:ℤ) := by decide +kernel
private theorem lpChunk1_9_53 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 53 = (-60:ℤ) := by decide +kernel
private theorem lpChunk1_9_54 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 54 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_9_55 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 55 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_9_56 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 56 = (-44:ℤ) := by decide +kernel
private theorem lpChunk1_9_57 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 57 = (-60:ℤ) := by decide +kernel
private theorem lpChunk1_9_58 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 58 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_9_59 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_9_60 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 60 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_9_61 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 61 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_9_62 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_9_63 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 63 = (0:ℤ) := by decide +kernel
private theorem lpAll1_9 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_9 j.val = lpChunkClaim1_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk1_9_0
  · exact lpChunk1_9_1
  · exact lpChunk1_9_2
  · exact lpChunk1_9_3
  · exact lpChunk1_9_4
  · exact lpChunk1_9_5
  · exact lpChunk1_9_6
  · exact lpChunk1_9_7
  · exact lpChunk1_9_8
  · exact lpChunk1_9_9
  · exact lpChunk1_9_10
  · exact lpChunk1_9_11
  · exact lpChunk1_9_12
  · exact lpChunk1_9_13
  · exact lpChunk1_9_14
  · exact lpChunk1_9_15
  · exact lpChunk1_9_16
  · exact lpChunk1_9_17
  · exact lpChunk1_9_18
  · exact lpChunk1_9_19
  · exact lpChunk1_9_20
  · exact lpChunk1_9_21
  · exact lpChunk1_9_22
  · exact lpChunk1_9_23
  · exact lpChunk1_9_24
  · exact lpChunk1_9_25
  · exact lpChunk1_9_26
  · exact lpChunk1_9_27
  · exact lpChunk1_9_28
  · exact lpChunk1_9_29
  · exact lpChunk1_9_30
  · exact lpChunk1_9_31
  · exact lpChunk1_9_32
  · exact lpChunk1_9_33
  · exact lpChunk1_9_34
  · exact lpChunk1_9_35
  · exact lpChunk1_9_36
  · exact lpChunk1_9_37
  · exact lpChunk1_9_38
  · exact lpChunk1_9_39
  · exact lpChunk1_9_40
  · exact lpChunk1_9_41
  · exact lpChunk1_9_42
  · exact lpChunk1_9_43
  · exact lpChunk1_9_44
  · exact lpChunk1_9_45
  · exact lpChunk1_9_46
  · exact lpChunk1_9_47
  · exact lpChunk1_9_48
  · exact lpChunk1_9_49
  · exact lpChunk1_9_50
  · exact lpChunk1_9_51
  · exact lpChunk1_9_52
  · exact lpChunk1_9_53
  · exact lpChunk1_9_54
  · exact lpChunk1_9_55
  · exact lpChunk1_9_56
  · exact lpChunk1_9_57
  · exact lpChunk1_9_58
  · exact lpChunk1_9_59
  · exact lpChunk1_9_60
  · exact lpChunk1_9_61
  · exact lpChunk1_9_62
  · exact lpChunk1_9_63
def lpNode1_9 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_9 := .leaf lpCombo1_9
  (lpPass_from_cached_chunks tenOrbitShape1 (shapeKnown 10 tenOrbitShape1) lpAssume1_9 lpCombo1_9 tenOrbitSlotMask1 tenOrbitSlotMask1_checked (fun j => lpChunkClaim1_9[j]!)
    (by decide +kernel) lpAll1_9 (by decide +kernel))

#print axioms lpNode1_9

end UnionClosedBoundary.FiniteMask
