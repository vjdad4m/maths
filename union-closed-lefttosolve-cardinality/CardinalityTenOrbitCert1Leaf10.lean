import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitCert1Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim1_10 : List ℤ := [-23, -6, -6, 0, -31, -2, -2, 0, -32, -4, -4, 0, -36, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -71, -17, -16, -2, -66, -13, -13, 0, -71, -13, -15, 0, -80, 0, 0, -3, -101, -22, -21, -8, -110, -18, -17, -3, -87, -21, -21, -4, -120, -17, -17, -3]
private theorem lpChunk1_10_0 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 0 = (-23:ℤ) := by decide +kernel
private theorem lpChunk1_10_1 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 1 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_10_2 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 2 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_10_3 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_4 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 4 = (-31:ℤ) := by decide +kernel
private theorem lpChunk1_10_5 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_10_6 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 6 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_10_7 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_8 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 8 = (-32:ℤ) := by decide +kernel
private theorem lpChunk1_10_9 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 9 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_10_10 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 10 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_10_11 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_12 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 12 = (-36:ℤ) := by decide +kernel
private theorem lpChunk1_10_13 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 13 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_10_14 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_10_15 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_16 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_17 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_18 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_19 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_20 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_21 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_22 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_23 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_24 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_25 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_26 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_27 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_28 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_29 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_30 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_31 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_32 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 32 = (-71:ℤ) := by decide +kernel
private theorem lpChunk1_10_33 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 33 = (-17:ℤ) := by decide +kernel
private theorem lpChunk1_10_34 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 34 = (-16:ℤ) := by decide +kernel
private theorem lpChunk1_10_35 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 35 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_10_36 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 36 = (-66:ℤ) := by decide +kernel
private theorem lpChunk1_10_37 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 37 = (-13:ℤ) := by decide +kernel
private theorem lpChunk1_10_38 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 38 = (-13:ℤ) := by decide +kernel
private theorem lpChunk1_10_39 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_40 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 40 = (-71:ℤ) := by decide +kernel
private theorem lpChunk1_10_41 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 41 = (-13:ℤ) := by decide +kernel
private theorem lpChunk1_10_42 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 42 = (-15:ℤ) := by decide +kernel
private theorem lpChunk1_10_43 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_44 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 44 = (-80:ℤ) := by decide +kernel
private theorem lpChunk1_10_45 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_46 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_10_47 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 47 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_10_48 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 48 = (-101:ℤ) := by decide +kernel
private theorem lpChunk1_10_49 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 49 = (-22:ℤ) := by decide +kernel
private theorem lpChunk1_10_50 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 50 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_10_51 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 51 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_10_52 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 52 = (-110:ℤ) := by decide +kernel
private theorem lpChunk1_10_53 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 53 = (-18:ℤ) := by decide +kernel
private theorem lpChunk1_10_54 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 54 = (-17:ℤ) := by decide +kernel
private theorem lpChunk1_10_55 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 55 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_10_56 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 56 = (-87:ℤ) := by decide +kernel
private theorem lpChunk1_10_57 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 57 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_10_58 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 58 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_10_59 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 59 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_10_60 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 60 = (-120:ℤ) := by decide +kernel
private theorem lpChunk1_10_61 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 61 = (-17:ℤ) := by decide +kernel
private theorem lpChunk1_10_62 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 62 = (-17:ℤ) := by decide +kernel
private theorem lpChunk1_10_63 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 63 = (-3:ℤ) := by decide +kernel
private theorem lpAll1_10 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_10 j.val = lpChunkClaim1_10[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk1_10_0
  · exact lpChunk1_10_1
  · exact lpChunk1_10_2
  · exact lpChunk1_10_3
  · exact lpChunk1_10_4
  · exact lpChunk1_10_5
  · exact lpChunk1_10_6
  · exact lpChunk1_10_7
  · exact lpChunk1_10_8
  · exact lpChunk1_10_9
  · exact lpChunk1_10_10
  · exact lpChunk1_10_11
  · exact lpChunk1_10_12
  · exact lpChunk1_10_13
  · exact lpChunk1_10_14
  · exact lpChunk1_10_15
  · exact lpChunk1_10_16
  · exact lpChunk1_10_17
  · exact lpChunk1_10_18
  · exact lpChunk1_10_19
  · exact lpChunk1_10_20
  · exact lpChunk1_10_21
  · exact lpChunk1_10_22
  · exact lpChunk1_10_23
  · exact lpChunk1_10_24
  · exact lpChunk1_10_25
  · exact lpChunk1_10_26
  · exact lpChunk1_10_27
  · exact lpChunk1_10_28
  · exact lpChunk1_10_29
  · exact lpChunk1_10_30
  · exact lpChunk1_10_31
  · exact lpChunk1_10_32
  · exact lpChunk1_10_33
  · exact lpChunk1_10_34
  · exact lpChunk1_10_35
  · exact lpChunk1_10_36
  · exact lpChunk1_10_37
  · exact lpChunk1_10_38
  · exact lpChunk1_10_39
  · exact lpChunk1_10_40
  · exact lpChunk1_10_41
  · exact lpChunk1_10_42
  · exact lpChunk1_10_43
  · exact lpChunk1_10_44
  · exact lpChunk1_10_45
  · exact lpChunk1_10_46
  · exact lpChunk1_10_47
  · exact lpChunk1_10_48
  · exact lpChunk1_10_49
  · exact lpChunk1_10_50
  · exact lpChunk1_10_51
  · exact lpChunk1_10_52
  · exact lpChunk1_10_53
  · exact lpChunk1_10_54
  · exact lpChunk1_10_55
  · exact lpChunk1_10_56
  · exact lpChunk1_10_57
  · exact lpChunk1_10_58
  · exact lpChunk1_10_59
  · exact lpChunk1_10_60
  · exact lpChunk1_10_61
  · exact lpChunk1_10_62
  · exact lpChunk1_10_63
def lpNode1_10 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_10 := .leaf lpCombo1_10
  (lpPass_from_cached_chunks tenOrbitShape1 (shapeKnown 10 tenOrbitShape1) lpAssume1_10 lpCombo1_10 tenOrbitSlotMask1 tenOrbitSlotMask1_checked (fun j => lpChunkClaim1_10[j]!)
    (by decide +kernel) lpAll1_10 (by decide +kernel))

#print axioms lpNode1_10

end UnionClosedBoundary.FiniteMask
