import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitCert1Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim1_14 : List ℤ := [-4, -17, 0, -8, -3, -15, 0, -1, -15, -45, -2, -10, -9, -36, -1, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -31, -36, -4, -23, -23, -47, 0, -10, -67, -62, -17, -41, -43, -56, 0, -16, -50, -47, -12, -28, -28, -64, 0, -28, -85, -82, -30, -54, -72, -113, -8, -57]
private theorem lpChunk1_14_0 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_14_1 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 1 = (-17:ℤ) := by decide +kernel
private theorem lpChunk1_14_2 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_3 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 3 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_14_4 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 4 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_14_5 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 5 = (-15:ℤ) := by decide +kernel
private theorem lpChunk1_14_6 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_7 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 7 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_14_8 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 8 = (-15:ℤ) := by decide +kernel
private theorem lpChunk1_14_9 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 9 = (-45:ℤ) := by decide +kernel
private theorem lpChunk1_14_10 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 10 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_14_11 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 11 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_14_12 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 12 = (-9:ℤ) := by decide +kernel
private theorem lpChunk1_14_13 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 13 = (-36:ℤ) := by decide +kernel
private theorem lpChunk1_14_14 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 14 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_14_15 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 15 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_14_16 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_17 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_18 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_19 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_20 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_21 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_22 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_23 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_24 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_25 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_26 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_27 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_28 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_29 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_30 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_31 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_32 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 32 = (-31:ℤ) := by decide +kernel
private theorem lpChunk1_14_33 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 33 = (-36:ℤ) := by decide +kernel
private theorem lpChunk1_14_34 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 34 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_14_35 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 35 = (-23:ℤ) := by decide +kernel
private theorem lpChunk1_14_36 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 36 = (-23:ℤ) := by decide +kernel
private theorem lpChunk1_14_37 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 37 = (-47:ℤ) := by decide +kernel
private theorem lpChunk1_14_38 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_39 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 39 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_14_40 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 40 = (-67:ℤ) := by decide +kernel
private theorem lpChunk1_14_41 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 41 = (-62:ℤ) := by decide +kernel
private theorem lpChunk1_14_42 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 42 = (-17:ℤ) := by decide +kernel
private theorem lpChunk1_14_43 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 43 = (-41:ℤ) := by decide +kernel
private theorem lpChunk1_14_44 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 44 = (-43:ℤ) := by decide +kernel
private theorem lpChunk1_14_45 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 45 = (-56:ℤ) := by decide +kernel
private theorem lpChunk1_14_46 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_47 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 47 = (-16:ℤ) := by decide +kernel
private theorem lpChunk1_14_48 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 48 = (-50:ℤ) := by decide +kernel
private theorem lpChunk1_14_49 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 49 = (-47:ℤ) := by decide +kernel
private theorem lpChunk1_14_50 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 50 = (-12:ℤ) := by decide +kernel
private theorem lpChunk1_14_51 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 51 = (-28:ℤ) := by decide +kernel
private theorem lpChunk1_14_52 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 52 = (-28:ℤ) := by decide +kernel
private theorem lpChunk1_14_53 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 53 = (-64:ℤ) := by decide +kernel
private theorem lpChunk1_14_54 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_14_55 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 55 = (-28:ℤ) := by decide +kernel
private theorem lpChunk1_14_56 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 56 = (-85:ℤ) := by decide +kernel
private theorem lpChunk1_14_57 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 57 = (-82:ℤ) := by decide +kernel
private theorem lpChunk1_14_58 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 58 = (-30:ℤ) := by decide +kernel
private theorem lpChunk1_14_59 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 59 = (-54:ℤ) := by decide +kernel
private theorem lpChunk1_14_60 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 60 = (-72:ℤ) := by decide +kernel
private theorem lpChunk1_14_61 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 61 = (-113:ℤ) := by decide +kernel
private theorem lpChunk1_14_62 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 62 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_14_63 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 63 = (-57:ℤ) := by decide +kernel
private theorem lpAll1_14 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_14 j.val = lpChunkClaim1_14[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk1_14_0
  · exact lpChunk1_14_1
  · exact lpChunk1_14_2
  · exact lpChunk1_14_3
  · exact lpChunk1_14_4
  · exact lpChunk1_14_5
  · exact lpChunk1_14_6
  · exact lpChunk1_14_7
  · exact lpChunk1_14_8
  · exact lpChunk1_14_9
  · exact lpChunk1_14_10
  · exact lpChunk1_14_11
  · exact lpChunk1_14_12
  · exact lpChunk1_14_13
  · exact lpChunk1_14_14
  · exact lpChunk1_14_15
  · exact lpChunk1_14_16
  · exact lpChunk1_14_17
  · exact lpChunk1_14_18
  · exact lpChunk1_14_19
  · exact lpChunk1_14_20
  · exact lpChunk1_14_21
  · exact lpChunk1_14_22
  · exact lpChunk1_14_23
  · exact lpChunk1_14_24
  · exact lpChunk1_14_25
  · exact lpChunk1_14_26
  · exact lpChunk1_14_27
  · exact lpChunk1_14_28
  · exact lpChunk1_14_29
  · exact lpChunk1_14_30
  · exact lpChunk1_14_31
  · exact lpChunk1_14_32
  · exact lpChunk1_14_33
  · exact lpChunk1_14_34
  · exact lpChunk1_14_35
  · exact lpChunk1_14_36
  · exact lpChunk1_14_37
  · exact lpChunk1_14_38
  · exact lpChunk1_14_39
  · exact lpChunk1_14_40
  · exact lpChunk1_14_41
  · exact lpChunk1_14_42
  · exact lpChunk1_14_43
  · exact lpChunk1_14_44
  · exact lpChunk1_14_45
  · exact lpChunk1_14_46
  · exact lpChunk1_14_47
  · exact lpChunk1_14_48
  · exact lpChunk1_14_49
  · exact lpChunk1_14_50
  · exact lpChunk1_14_51
  · exact lpChunk1_14_52
  · exact lpChunk1_14_53
  · exact lpChunk1_14_54
  · exact lpChunk1_14_55
  · exact lpChunk1_14_56
  · exact lpChunk1_14_57
  · exact lpChunk1_14_58
  · exact lpChunk1_14_59
  · exact lpChunk1_14_60
  · exact lpChunk1_14_61
  · exact lpChunk1_14_62
  · exact lpChunk1_14_63
def lpNode1_14 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_14 := .leaf lpCombo1_14
  (lpPass_from_cached_chunks tenOrbitShape1 (shapeKnown 10 tenOrbitShape1) lpAssume1_14 lpCombo1_14 tenOrbitSlotMask1 tenOrbitSlotMask1_checked (fun j => lpChunkClaim1_14[j]!)
    (by decide +kernel) lpAll1_14 (by decide +kernel))

#print axioms lpNode1_14

end UnionClosedBoundary.FiniteMask
