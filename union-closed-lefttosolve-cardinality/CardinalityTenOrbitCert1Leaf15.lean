import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitCert1Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim1_15 : List ℤ := [-3, -15, -1, -8, -1, -11, 0, -1, -20, -49, -9, -33, -4, -33, 0, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -22, -34, -8, -31, -8, -31, 0, -12, -49, -63, -16, -48, -17, -29, 0, -25, -31, -46, -8, -37, -8, -37, 0, -24, -91, -99, -51, -87, -28, -92, -12, -58]
private theorem lpChunk1_15_0 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_15_1 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 1 = (-15:ℤ) := by decide +kernel
private theorem lpChunk1_15_2 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 2 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_15_3 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 3 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_15_4 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 4 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_15_5 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 5 = (-11:ℤ) := by decide +kernel
private theorem lpChunk1_15_6 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_7 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 7 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_15_8 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 8 = (-20:ℤ) := by decide +kernel
private theorem lpChunk1_15_9 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 9 = (-49:ℤ) := by decide +kernel
private theorem lpChunk1_15_10 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 10 = (-9:ℤ) := by decide +kernel
private theorem lpChunk1_15_11 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 11 = (-33:ℤ) := by decide +kernel
private theorem lpChunk1_15_12 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 12 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_15_13 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 13 = (-33:ℤ) := by decide +kernel
private theorem lpChunk1_15_14 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_15 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 15 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_15_16 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_17 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_18 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_19 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_20 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_21 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_22 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_23 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_24 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_25 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_26 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_27 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_28 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_29 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_30 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_31 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_32 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 32 = (-22:ℤ) := by decide +kernel
private theorem lpChunk1_15_33 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 33 = (-34:ℤ) := by decide +kernel
private theorem lpChunk1_15_34 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 34 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_15_35 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 35 = (-31:ℤ) := by decide +kernel
private theorem lpChunk1_15_36 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 36 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_15_37 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 37 = (-31:ℤ) := by decide +kernel
private theorem lpChunk1_15_38 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_39 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 39 = (-12:ℤ) := by decide +kernel
private theorem lpChunk1_15_40 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 40 = (-49:ℤ) := by decide +kernel
private theorem lpChunk1_15_41 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 41 = (-63:ℤ) := by decide +kernel
private theorem lpChunk1_15_42 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 42 = (-16:ℤ) := by decide +kernel
private theorem lpChunk1_15_43 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 43 = (-48:ℤ) := by decide +kernel
private theorem lpChunk1_15_44 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 44 = (-17:ℤ) := by decide +kernel
private theorem lpChunk1_15_45 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 45 = (-29:ℤ) := by decide +kernel
private theorem lpChunk1_15_46 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_47 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 47 = (-25:ℤ) := by decide +kernel
private theorem lpChunk1_15_48 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 48 = (-31:ℤ) := by decide +kernel
private theorem lpChunk1_15_49 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 49 = (-46:ℤ) := by decide +kernel
private theorem lpChunk1_15_50 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 50 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_15_51 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 51 = (-37:ℤ) := by decide +kernel
private theorem lpChunk1_15_52 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 52 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_15_53 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 53 = (-37:ℤ) := by decide +kernel
private theorem lpChunk1_15_54 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_15_55 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 55 = (-24:ℤ) := by decide +kernel
private theorem lpChunk1_15_56 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 56 = (-91:ℤ) := by decide +kernel
private theorem lpChunk1_15_57 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 57 = (-99:ℤ) := by decide +kernel
private theorem lpChunk1_15_58 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 58 = (-51:ℤ) := by decide +kernel
private theorem lpChunk1_15_59 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 59 = (-87:ℤ) := by decide +kernel
private theorem lpChunk1_15_60 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 60 = (-28:ℤ) := by decide +kernel
private theorem lpChunk1_15_61 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 61 = (-92:ℤ) := by decide +kernel
private theorem lpChunk1_15_62 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 62 = (-12:ℤ) := by decide +kernel
private theorem lpChunk1_15_63 : lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 63 = (-58:ℤ) := by decide +kernel
private theorem lpAll1_15 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask1 lpCombo1_15 j.val = lpChunkClaim1_15[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk1_15_0
  · exact lpChunk1_15_1
  · exact lpChunk1_15_2
  · exact lpChunk1_15_3
  · exact lpChunk1_15_4
  · exact lpChunk1_15_5
  · exact lpChunk1_15_6
  · exact lpChunk1_15_7
  · exact lpChunk1_15_8
  · exact lpChunk1_15_9
  · exact lpChunk1_15_10
  · exact lpChunk1_15_11
  · exact lpChunk1_15_12
  · exact lpChunk1_15_13
  · exact lpChunk1_15_14
  · exact lpChunk1_15_15
  · exact lpChunk1_15_16
  · exact lpChunk1_15_17
  · exact lpChunk1_15_18
  · exact lpChunk1_15_19
  · exact lpChunk1_15_20
  · exact lpChunk1_15_21
  · exact lpChunk1_15_22
  · exact lpChunk1_15_23
  · exact lpChunk1_15_24
  · exact lpChunk1_15_25
  · exact lpChunk1_15_26
  · exact lpChunk1_15_27
  · exact lpChunk1_15_28
  · exact lpChunk1_15_29
  · exact lpChunk1_15_30
  · exact lpChunk1_15_31
  · exact lpChunk1_15_32
  · exact lpChunk1_15_33
  · exact lpChunk1_15_34
  · exact lpChunk1_15_35
  · exact lpChunk1_15_36
  · exact lpChunk1_15_37
  · exact lpChunk1_15_38
  · exact lpChunk1_15_39
  · exact lpChunk1_15_40
  · exact lpChunk1_15_41
  · exact lpChunk1_15_42
  · exact lpChunk1_15_43
  · exact lpChunk1_15_44
  · exact lpChunk1_15_45
  · exact lpChunk1_15_46
  · exact lpChunk1_15_47
  · exact lpChunk1_15_48
  · exact lpChunk1_15_49
  · exact lpChunk1_15_50
  · exact lpChunk1_15_51
  · exact lpChunk1_15_52
  · exact lpChunk1_15_53
  · exact lpChunk1_15_54
  · exact lpChunk1_15_55
  · exact lpChunk1_15_56
  · exact lpChunk1_15_57
  · exact lpChunk1_15_58
  · exact lpChunk1_15_59
  · exact lpChunk1_15_60
  · exact lpChunk1_15_61
  · exact lpChunk1_15_62
  · exact lpChunk1_15_63
def lpNode1_15 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_15 := .leaf lpCombo1_15
  (lpPass_from_cached_chunks tenOrbitShape1 (shapeKnown 10 tenOrbitShape1) lpAssume1_15 lpCombo1_15 tenOrbitSlotMask1 tenOrbitSlotMask1_checked (fun j => lpChunkClaim1_15[j]!)
    (by decide +kernel) lpAll1_15 (by decide +kernel))

#print axioms lpNode1_15

end UnionClosedBoundary.FiniteMask
