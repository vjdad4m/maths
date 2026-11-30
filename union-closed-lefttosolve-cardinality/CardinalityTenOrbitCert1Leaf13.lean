import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitCert1Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim1_13 : List ℤ := [-3, -2, 0, 0, -30, -19, -20, -4, -21, -10, -11, -2, -88, -58, -59, -23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, -2, -2, 0, -47, -14, -15, -1, -33, -8, -8, 0, -81, -30, -30, -10, -18, -3, -3, 0, -66, -16, -16, -3, -48, -10, -11, -3, -136, -57, -53, -26]
private theorem lpChunk1_13_0 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_13_1 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_13_2 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_3 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_4 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 4 = (-30:ℤ) := by decide +kernel
private theorem lpChunk1_13_5 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 5 = (-19:ℤ) := by decide +kernel
private theorem lpChunk1_13_6 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 6 = (-20:ℤ) := by decide +kernel
private theorem lpChunk1_13_7 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 7 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_13_8 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 8 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_13_9 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 9 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_13_10 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 10 = (-11:ℤ) := by decide +kernel
private theorem lpChunk1_13_11 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 11 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_13_12 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 12 = (-88:ℤ) := by decide +kernel
private theorem lpChunk1_13_13 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 13 = (-58:ℤ) := by decide +kernel
private theorem lpChunk1_13_14 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 14 = (-59:ℤ) := by decide +kernel
private theorem lpChunk1_13_15 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 15 = (-23:ℤ) := by decide +kernel
private theorem lpChunk1_13_16 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_17 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_18 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_19 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_20 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_21 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_22 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_23 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_24 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_25 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_26 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_27 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_28 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_29 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_30 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_31 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_32 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 32 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_13_33 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 33 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_13_34 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 34 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_13_35 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_36 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 36 = (-47:ℤ) := by decide +kernel
private theorem lpChunk1_13_37 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 37 = (-14:ℤ) := by decide +kernel
private theorem lpChunk1_13_38 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 38 = (-15:ℤ) := by decide +kernel
private theorem lpChunk1_13_39 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 39 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_13_40 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 40 = (-33:ℤ) := by decide +kernel
private theorem lpChunk1_13_41 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 41 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_13_42 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 42 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_13_43 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_44 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 44 = (-81:ℤ) := by decide +kernel
private theorem lpChunk1_13_45 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 45 = (-30:ℤ) := by decide +kernel
private theorem lpChunk1_13_46 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 46 = (-30:ℤ) := by decide +kernel
private theorem lpChunk1_13_47 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 47 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_13_48 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 48 = (-18:ℤ) := by decide +kernel
private theorem lpChunk1_13_49 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_13_50 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_13_51 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_13_52 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 52 = (-66:ℤ) := by decide +kernel
private theorem lpChunk1_13_53 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 53 = (-16:ℤ) := by decide +kernel
private theorem lpChunk1_13_54 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 54 = (-16:ℤ) := by decide +kernel
private theorem lpChunk1_13_55 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 55 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_13_56 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 56 = (-48:ℤ) := by decide +kernel
private theorem lpChunk1_13_57 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 57 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_13_58 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 58 = (-11:ℤ) := by decide +kernel
private theorem lpChunk1_13_59 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 59 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_13_60 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 60 = (-136:ℤ) := by decide +kernel
private theorem lpChunk1_13_61 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 61 = (-57:ℤ) := by decide +kernel
private theorem lpChunk1_13_62 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 62 = (-53:ℤ) := by decide +kernel
private theorem lpChunk1_13_63 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 63 = (-26:ℤ) := by decide +kernel
private theorem lpAll1_13 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_13 j.val = lpChunkClaim1_13[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk1_13_0
  · exact lpChunk1_13_1
  · exact lpChunk1_13_2
  · exact lpChunk1_13_3
  · exact lpChunk1_13_4
  · exact lpChunk1_13_5
  · exact lpChunk1_13_6
  · exact lpChunk1_13_7
  · exact lpChunk1_13_8
  · exact lpChunk1_13_9
  · exact lpChunk1_13_10
  · exact lpChunk1_13_11
  · exact lpChunk1_13_12
  · exact lpChunk1_13_13
  · exact lpChunk1_13_14
  · exact lpChunk1_13_15
  · exact lpChunk1_13_16
  · exact lpChunk1_13_17
  · exact lpChunk1_13_18
  · exact lpChunk1_13_19
  · exact lpChunk1_13_20
  · exact lpChunk1_13_21
  · exact lpChunk1_13_22
  · exact lpChunk1_13_23
  · exact lpChunk1_13_24
  · exact lpChunk1_13_25
  · exact lpChunk1_13_26
  · exact lpChunk1_13_27
  · exact lpChunk1_13_28
  · exact lpChunk1_13_29
  · exact lpChunk1_13_30
  · exact lpChunk1_13_31
  · exact lpChunk1_13_32
  · exact lpChunk1_13_33
  · exact lpChunk1_13_34
  · exact lpChunk1_13_35
  · exact lpChunk1_13_36
  · exact lpChunk1_13_37
  · exact lpChunk1_13_38
  · exact lpChunk1_13_39
  · exact lpChunk1_13_40
  · exact lpChunk1_13_41
  · exact lpChunk1_13_42
  · exact lpChunk1_13_43
  · exact lpChunk1_13_44
  · exact lpChunk1_13_45
  · exact lpChunk1_13_46
  · exact lpChunk1_13_47
  · exact lpChunk1_13_48
  · exact lpChunk1_13_49
  · exact lpChunk1_13_50
  · exact lpChunk1_13_51
  · exact lpChunk1_13_52
  · exact lpChunk1_13_53
  · exact lpChunk1_13_54
  · exact lpChunk1_13_55
  · exact lpChunk1_13_56
  · exact lpChunk1_13_57
  · exact lpChunk1_13_58
  · exact lpChunk1_13_59
  · exact lpChunk1_13_60
  · exact lpChunk1_13_61
  · exact lpChunk1_13_62
  · exact lpChunk1_13_63
def lpNode1_13 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_13 := .leaf lpCombo1_13
  (lpPass_from_cached_chunks tenOrbitShape1 (shapeKnown 10 tenOrbitShape1) lpAssume1_13 lpCombo1_13 tenOrbitSlotMask1 tenOrbitSlotMask1_checked (fun j => lpChunkClaim1_13[j]!)
    (by decide +kernel) lpAll1_13 (by decide +kernel))

#print axioms lpNode1_13

end UnionClosedBoundary.FiniteMask
