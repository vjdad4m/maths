import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitCert1Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim1_3 : List ℤ := [0, 0, 0, -2, 0, -2, -2, -12, 0, -2, -2, -12, -3, -12, -8, -21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -13, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, -10, 0, -10, -10, -55]
private theorem lpChunk1_3_0 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_1 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_2 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_3 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 3 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_3_4 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_5 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_3_6 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 6 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_3_7 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 7 = (-12:ℤ) := by decide +kernel
private theorem lpChunk1_3_8 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_9 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_3_10 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 10 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_3_11 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 11 = (-12:ℤ) := by decide +kernel
private theorem lpChunk1_3_12 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 12 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_3_13 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 13 = (-12:ℤ) := by decide +kernel
private theorem lpChunk1_3_14 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_3_15 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 15 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_3_16 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_17 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_18 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_19 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_20 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_21 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_22 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_23 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_24 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_25 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_26 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_27 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_28 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_29 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_30 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_31 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_32 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_33 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_34 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_35 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_36 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_37 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_38 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_39 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_40 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_41 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_42 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_43 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_44 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_45 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_46 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_47 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 47 = (-13:ℤ) := by decide +kernel
private theorem lpChunk1_3_48 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_49 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_50 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_51 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_52 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_53 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_54 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_55 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 55 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_3_56 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_57 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_58 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_59 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 59 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_3_60 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_61 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 61 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_3_62 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 62 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_3_63 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 63 = (-55:ℤ) := by decide +kernel
private theorem lpAll1_3 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_3 j.val = lpChunkClaim1_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk1_3_0
  · exact lpChunk1_3_1
  · exact lpChunk1_3_2
  · exact lpChunk1_3_3
  · exact lpChunk1_3_4
  · exact lpChunk1_3_5
  · exact lpChunk1_3_6
  · exact lpChunk1_3_7
  · exact lpChunk1_3_8
  · exact lpChunk1_3_9
  · exact lpChunk1_3_10
  · exact lpChunk1_3_11
  · exact lpChunk1_3_12
  · exact lpChunk1_3_13
  · exact lpChunk1_3_14
  · exact lpChunk1_3_15
  · exact lpChunk1_3_16
  · exact lpChunk1_3_17
  · exact lpChunk1_3_18
  · exact lpChunk1_3_19
  · exact lpChunk1_3_20
  · exact lpChunk1_3_21
  · exact lpChunk1_3_22
  · exact lpChunk1_3_23
  · exact lpChunk1_3_24
  · exact lpChunk1_3_25
  · exact lpChunk1_3_26
  · exact lpChunk1_3_27
  · exact lpChunk1_3_28
  · exact lpChunk1_3_29
  · exact lpChunk1_3_30
  · exact lpChunk1_3_31
  · exact lpChunk1_3_32
  · exact lpChunk1_3_33
  · exact lpChunk1_3_34
  · exact lpChunk1_3_35
  · exact lpChunk1_3_36
  · exact lpChunk1_3_37
  · exact lpChunk1_3_38
  · exact lpChunk1_3_39
  · exact lpChunk1_3_40
  · exact lpChunk1_3_41
  · exact lpChunk1_3_42
  · exact lpChunk1_3_43
  · exact lpChunk1_3_44
  · exact lpChunk1_3_45
  · exact lpChunk1_3_46
  · exact lpChunk1_3_47
  · exact lpChunk1_3_48
  · exact lpChunk1_3_49
  · exact lpChunk1_3_50
  · exact lpChunk1_3_51
  · exact lpChunk1_3_52
  · exact lpChunk1_3_53
  · exact lpChunk1_3_54
  · exact lpChunk1_3_55
  · exact lpChunk1_3_56
  · exact lpChunk1_3_57
  · exact lpChunk1_3_58
  · exact lpChunk1_3_59
  · exact lpChunk1_3_60
  · exact lpChunk1_3_61
  · exact lpChunk1_3_62
  · exact lpChunk1_3_63
def lpNode1_3 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_3 := .leaf lpCombo1_3
  (lpPass_from_cached_chunks tenOrbitShape1 (shapeKnown 10 tenOrbitShape1) lpAssume1_3 lpCombo1_3 tenOrbitSlotMask1 tenOrbitSlotMask1_checked (fun j => lpChunkClaim1_3[j]!)
    (by decide +kernel) lpAll1_3 (by decide +kernel))

#print axioms lpNode1_3

end UnionClosedBoundary.FiniteMask
