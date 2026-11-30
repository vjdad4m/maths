import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitCert1Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim1_4 : List ℤ := [-35, -51, -52, -36, -51, -36, -37, -11, -53, -37, -36, -11, -37, -11, -10, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -41, -42, -42, -21, -42, -21, -21, -5, -42, -21, -21, -5, -21, -5, -5, 0, -79, -56, -56, -23, -56, -23, -30, -5, -56, -23, -23, -5, -23, -5, -5, 0]
private theorem lpChunk1_4_0 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 0 = (-35:ℤ) := by decide +kernel
private theorem lpChunk1_4_1 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 1 = (-51:ℤ) := by decide +kernel
private theorem lpChunk1_4_2 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 2 = (-52:ℤ) := by decide +kernel
private theorem lpChunk1_4_3 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 3 = (-36:ℤ) := by decide +kernel
private theorem lpChunk1_4_4 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 4 = (-51:ℤ) := by decide +kernel
private theorem lpChunk1_4_5 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 5 = (-36:ℤ) := by decide +kernel
private theorem lpChunk1_4_6 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 6 = (-37:ℤ) := by decide +kernel
private theorem lpChunk1_4_7 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 7 = (-11:ℤ) := by decide +kernel
private theorem lpChunk1_4_8 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 8 = (-53:ℤ) := by decide +kernel
private theorem lpChunk1_4_9 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 9 = (-37:ℤ) := by decide +kernel
private theorem lpChunk1_4_10 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 10 = (-36:ℤ) := by decide +kernel
private theorem lpChunk1_4_11 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 11 = (-11:ℤ) := by decide +kernel
private theorem lpChunk1_4_12 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 12 = (-37:ℤ) := by decide +kernel
private theorem lpChunk1_4_13 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 13 = (-11:ℤ) := by decide +kernel
private theorem lpChunk1_4_14 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 14 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_4_15 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 15 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_4_16 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_17 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_18 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_19 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_20 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_21 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_22 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_23 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_24 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_25 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_26 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_27 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_28 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_29 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_30 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_31 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_32 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 32 = (-41:ℤ) := by decide +kernel
private theorem lpChunk1_4_33 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 33 = (-42:ℤ) := by decide +kernel
private theorem lpChunk1_4_34 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 34 = (-42:ℤ) := by decide +kernel
private theorem lpChunk1_4_35 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 35 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_4_36 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 36 = (-42:ℤ) := by decide +kernel
private theorem lpChunk1_4_37 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 37 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_4_38 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 38 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_4_39 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 39 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_4_40 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 40 = (-42:ℤ) := by decide +kernel
private theorem lpChunk1_4_41 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 41 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_4_42 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 42 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_4_43 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 43 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_4_44 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 44 = (-21:ℤ) := by decide +kernel
private theorem lpChunk1_4_45 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 45 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_4_46 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 46 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_4_47 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_4_48 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 48 = (-79:ℤ) := by decide +kernel
private theorem lpChunk1_4_49 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 49 = (-56:ℤ) := by decide +kernel
private theorem lpChunk1_4_50 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 50 = (-56:ℤ) := by decide +kernel
private theorem lpChunk1_4_51 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 51 = (-23:ℤ) := by decide +kernel
private theorem lpChunk1_4_52 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 52 = (-56:ℤ) := by decide +kernel
private theorem lpChunk1_4_53 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 53 = (-23:ℤ) := by decide +kernel
private theorem lpChunk1_4_54 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 54 = (-30:ℤ) := by decide +kernel
private theorem lpChunk1_4_55 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 55 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_4_56 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 56 = (-56:ℤ) := by decide +kernel
private theorem lpChunk1_4_57 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 57 = (-23:ℤ) := by decide +kernel
private theorem lpChunk1_4_58 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 58 = (-23:ℤ) := by decide +kernel
private theorem lpChunk1_4_59 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_4_60 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 60 = (-23:ℤ) := by decide +kernel
private theorem lpChunk1_4_61 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 61 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_4_62 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 62 = (-5:ℤ) := by decide +kernel
private theorem lpChunk1_4_63 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 63 = (0:ℤ) := by decide +kernel
private theorem lpAll1_4 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_4 j.val = lpChunkClaim1_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk1_4_0
  · exact lpChunk1_4_1
  · exact lpChunk1_4_2
  · exact lpChunk1_4_3
  · exact lpChunk1_4_4
  · exact lpChunk1_4_5
  · exact lpChunk1_4_6
  · exact lpChunk1_4_7
  · exact lpChunk1_4_8
  · exact lpChunk1_4_9
  · exact lpChunk1_4_10
  · exact lpChunk1_4_11
  · exact lpChunk1_4_12
  · exact lpChunk1_4_13
  · exact lpChunk1_4_14
  · exact lpChunk1_4_15
  · exact lpChunk1_4_16
  · exact lpChunk1_4_17
  · exact lpChunk1_4_18
  · exact lpChunk1_4_19
  · exact lpChunk1_4_20
  · exact lpChunk1_4_21
  · exact lpChunk1_4_22
  · exact lpChunk1_4_23
  · exact lpChunk1_4_24
  · exact lpChunk1_4_25
  · exact lpChunk1_4_26
  · exact lpChunk1_4_27
  · exact lpChunk1_4_28
  · exact lpChunk1_4_29
  · exact lpChunk1_4_30
  · exact lpChunk1_4_31
  · exact lpChunk1_4_32
  · exact lpChunk1_4_33
  · exact lpChunk1_4_34
  · exact lpChunk1_4_35
  · exact lpChunk1_4_36
  · exact lpChunk1_4_37
  · exact lpChunk1_4_38
  · exact lpChunk1_4_39
  · exact lpChunk1_4_40
  · exact lpChunk1_4_41
  · exact lpChunk1_4_42
  · exact lpChunk1_4_43
  · exact lpChunk1_4_44
  · exact lpChunk1_4_45
  · exact lpChunk1_4_46
  · exact lpChunk1_4_47
  · exact lpChunk1_4_48
  · exact lpChunk1_4_49
  · exact lpChunk1_4_50
  · exact lpChunk1_4_51
  · exact lpChunk1_4_52
  · exact lpChunk1_4_53
  · exact lpChunk1_4_54
  · exact lpChunk1_4_55
  · exact lpChunk1_4_56
  · exact lpChunk1_4_57
  · exact lpChunk1_4_58
  · exact lpChunk1_4_59
  · exact lpChunk1_4_60
  · exact lpChunk1_4_61
  · exact lpChunk1_4_62
  · exact lpChunk1_4_63
def lpNode1_4 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_4 := .leaf lpCombo1_4
  (lpPass_from_cached_chunks tenOrbitShape1 (shapeKnown 10 tenOrbitShape1) lpAssume1_4 lpCombo1_4 tenOrbitSlotMask1 tenOrbitSlotMask1_checked (fun j => lpChunkClaim1_4[j]!)
    (by decide +kernel) lpAll1_4 (by decide +kernel))

#print axioms lpNode1_4

end UnionClosedBoundary.FiniteMask
