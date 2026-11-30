import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_18 : List ℤ := [-20, -13, 0, 0, -11, -1, 0, 0, -46, -24, 0, 0, -22, 0, 0, 0, -16, -3, 0, 0, -1, 0, 0, 0, -27, -2, 0, 0, -1, 0, 0, 0, -46, -28, 0, 0, -18, -1, 0, 0, -66, -33, 0, 0, -30, -2, 0, 0, -44, -16, 0, 0, -9, 0, 0, 0, -54, -17, 0, 0, -9, 0, -1, -1]
private theorem lpChunk17_18_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 0 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_18_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 1 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_18_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 4 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_18_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 5 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_18_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 8 = (-46:ℤ) := by decide +kernel
private theorem lpChunk17_18_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 9 = (-24:ℤ) := by decide +kernel
private theorem lpChunk17_18_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 12 = (-22:ℤ) := by decide +kernel
private theorem lpChunk17_18_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 16 = (-16:ℤ) := by decide +kernel
private theorem lpChunk17_18_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 17 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_18_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_18_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 24 = (-27:ℤ) := by decide +kernel
private theorem lpChunk17_18_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_18_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 28 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_18_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 32 = (-46:ℤ) := by decide +kernel
private theorem lpChunk17_18_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 33 = (-28:ℤ) := by decide +kernel
private theorem lpChunk17_18_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 36 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_18_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 37 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_18_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 40 = (-66:ℤ) := by decide +kernel
private theorem lpChunk17_18_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 41 = (-33:ℤ) := by decide +kernel
private theorem lpChunk17_18_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 44 = (-30:ℤ) := by decide +kernel
private theorem lpChunk17_18_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_18_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 48 = (-44:ℤ) := by decide +kernel
private theorem lpChunk17_18_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 49 = (-16:ℤ) := by decide +kernel
private theorem lpChunk17_18_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 52 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_18_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 56 = (-54:ℤ) := by decide +kernel
private theorem lpChunk17_18_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 57 = (-17:ℤ) := by decide +kernel
private theorem lpChunk17_18_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 60 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_18_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_18_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 62 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_18_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 63 = (-1:ℤ) := by decide +kernel
private theorem lpAll17_18 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_18 j.val = lpChunkClaim17_18[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_18_0
  · exact lpChunk17_18_1
  · exact lpChunk17_18_2
  · exact lpChunk17_18_3
  · exact lpChunk17_18_4
  · exact lpChunk17_18_5
  · exact lpChunk17_18_6
  · exact lpChunk17_18_7
  · exact lpChunk17_18_8
  · exact lpChunk17_18_9
  · exact lpChunk17_18_10
  · exact lpChunk17_18_11
  · exact lpChunk17_18_12
  · exact lpChunk17_18_13
  · exact lpChunk17_18_14
  · exact lpChunk17_18_15
  · exact lpChunk17_18_16
  · exact lpChunk17_18_17
  · exact lpChunk17_18_18
  · exact lpChunk17_18_19
  · exact lpChunk17_18_20
  · exact lpChunk17_18_21
  · exact lpChunk17_18_22
  · exact lpChunk17_18_23
  · exact lpChunk17_18_24
  · exact lpChunk17_18_25
  · exact lpChunk17_18_26
  · exact lpChunk17_18_27
  · exact lpChunk17_18_28
  · exact lpChunk17_18_29
  · exact lpChunk17_18_30
  · exact lpChunk17_18_31
  · exact lpChunk17_18_32
  · exact lpChunk17_18_33
  · exact lpChunk17_18_34
  · exact lpChunk17_18_35
  · exact lpChunk17_18_36
  · exact lpChunk17_18_37
  · exact lpChunk17_18_38
  · exact lpChunk17_18_39
  · exact lpChunk17_18_40
  · exact lpChunk17_18_41
  · exact lpChunk17_18_42
  · exact lpChunk17_18_43
  · exact lpChunk17_18_44
  · exact lpChunk17_18_45
  · exact lpChunk17_18_46
  · exact lpChunk17_18_47
  · exact lpChunk17_18_48
  · exact lpChunk17_18_49
  · exact lpChunk17_18_50
  · exact lpChunk17_18_51
  · exact lpChunk17_18_52
  · exact lpChunk17_18_53
  · exact lpChunk17_18_54
  · exact lpChunk17_18_55
  · exact lpChunk17_18_56
  · exact lpChunk17_18_57
  · exact lpChunk17_18_58
  · exact lpChunk17_18_59
  · exact lpChunk17_18_60
  · exact lpChunk17_18_61
  · exact lpChunk17_18_62
  · exact lpChunk17_18_63
def lpNode17_18 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_18 := .leaf lpCombo17_18
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_18 lpCombo17_18 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_18[j]!)
    (by decide +kernel) lpAll17_18 (by decide +kernel))

#print axioms lpNode17_18

end UnionClosedBoundary.FiniteMask
