import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitCert1Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim1_8 : List ℤ := [-9, -8, -8, -16, -8, -16, -17, -33, -8, -16, -16, -30, -16, -31, -31, -54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, -3, 0, -2, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, -8, -1, -3, -3, 0, -2, 0, 0, -6, -2, 0, 0, -6, 0, -7, -6, -26]
private theorem lpChunk1_8_0 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 0 = (-9:ℤ) := by decide +kernel
private theorem lpChunk1_8_1 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 1 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_8_2 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_8_3 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 3 = (-16:ℤ) := by decide +kernel
private theorem lpChunk1_8_4 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 4 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_8_5 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 5 = (-16:ℤ) := by decide +kernel
private theorem lpChunk1_8_6 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 6 = (-17:ℤ) := by decide +kernel
private theorem lpChunk1_8_7 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 7 = (-33:ℤ) := by decide +kernel
private theorem lpChunk1_8_8 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 8 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_8_9 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 9 = (-16:ℤ) := by decide +kernel
private theorem lpChunk1_8_10 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 10 = (-16:ℤ) := by decide +kernel
private theorem lpChunk1_8_11 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 11 = (-30:ℤ) := by decide +kernel
private theorem lpChunk1_8_12 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 12 = (-16:ℤ) := by decide +kernel
private theorem lpChunk1_8_13 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 13 = (-31:ℤ) := by decide +kernel
private theorem lpChunk1_8_14 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 14 = (-31:ℤ) := by decide +kernel
private theorem lpChunk1_8_15 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 15 = (-54:ℤ) := by decide +kernel
private theorem lpChunk1_8_16 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_17 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_18 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_19 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_20 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_21 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_22 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_23 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_24 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_25 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_26 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_27 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_28 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_29 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_30 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_31 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_32 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_8_33 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 33 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_8_34 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_8_35 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_36 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_8_37 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_38 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_39 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_40 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 40 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_8_41 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_42 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_43 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_44 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_45 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_46 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_47 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 47 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_8_48 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 48 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_8_49 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_8_50 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_8_51 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_52 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_8_53 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_54 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_55 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 55 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_8_56 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_8_57 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_58 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_59 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 59 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_8_60 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_8_61 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 61 = (-7:ℤ) := by decide +kernel
private theorem lpChunk1_8_62 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 62 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_8_63 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 63 = (-26:ℤ) := by decide +kernel
private theorem lpAll1_8 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_8 j.val = lpChunkClaim1_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk1_8_0
  · exact lpChunk1_8_1
  · exact lpChunk1_8_2
  · exact lpChunk1_8_3
  · exact lpChunk1_8_4
  · exact lpChunk1_8_5
  · exact lpChunk1_8_6
  · exact lpChunk1_8_7
  · exact lpChunk1_8_8
  · exact lpChunk1_8_9
  · exact lpChunk1_8_10
  · exact lpChunk1_8_11
  · exact lpChunk1_8_12
  · exact lpChunk1_8_13
  · exact lpChunk1_8_14
  · exact lpChunk1_8_15
  · exact lpChunk1_8_16
  · exact lpChunk1_8_17
  · exact lpChunk1_8_18
  · exact lpChunk1_8_19
  · exact lpChunk1_8_20
  · exact lpChunk1_8_21
  · exact lpChunk1_8_22
  · exact lpChunk1_8_23
  · exact lpChunk1_8_24
  · exact lpChunk1_8_25
  · exact lpChunk1_8_26
  · exact lpChunk1_8_27
  · exact lpChunk1_8_28
  · exact lpChunk1_8_29
  · exact lpChunk1_8_30
  · exact lpChunk1_8_31
  · exact lpChunk1_8_32
  · exact lpChunk1_8_33
  · exact lpChunk1_8_34
  · exact lpChunk1_8_35
  · exact lpChunk1_8_36
  · exact lpChunk1_8_37
  · exact lpChunk1_8_38
  · exact lpChunk1_8_39
  · exact lpChunk1_8_40
  · exact lpChunk1_8_41
  · exact lpChunk1_8_42
  · exact lpChunk1_8_43
  · exact lpChunk1_8_44
  · exact lpChunk1_8_45
  · exact lpChunk1_8_46
  · exact lpChunk1_8_47
  · exact lpChunk1_8_48
  · exact lpChunk1_8_49
  · exact lpChunk1_8_50
  · exact lpChunk1_8_51
  · exact lpChunk1_8_52
  · exact lpChunk1_8_53
  · exact lpChunk1_8_54
  · exact lpChunk1_8_55
  · exact lpChunk1_8_56
  · exact lpChunk1_8_57
  · exact lpChunk1_8_58
  · exact lpChunk1_8_59
  · exact lpChunk1_8_60
  · exact lpChunk1_8_61
  · exact lpChunk1_8_62
  · exact lpChunk1_8_63
def lpNode1_8 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_8 := .leaf lpCombo1_8
  (lpPass_from_cached_chunks tenOrbitShape1 (shapeKnown 10 tenOrbitShape1) lpAssume1_8 lpCombo1_8 tenOrbitSlotMask1 tenOrbitSlotMask1_checked (fun j => lpChunkClaim1_8[j]!)
    (by decide +kernel) lpAll1_8 (by decide +kernel))

#print axioms lpNode1_8

end UnionClosedBoundary.FiniteMask
