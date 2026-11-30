import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_22 : List ℤ := [0, -3, 0, -1, 0, -2, 0, 0, -5, -14, -3, -4, -2, -4, 0, 0, -5, -14, -3, -4, -2, -4, 0, 0, -22, -42, -6, -4, -6, -9, 0, 0, -6, -18, -3, -9, -3, -9, 0, 0, -22, -32, -10, -13, -11, -13, 0, 0, -22, -37, -11, -13, -11, -13, 0, 0, -41, -48, -14, -14, -14, -14, -1, 0]
private theorem lpChunk126_22_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 1 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_22_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 3 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_22_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_22_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 8 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_22_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 9 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_22_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 10 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_22_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 11 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_22_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_22_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 13 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_22_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 16 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_22_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 17 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_22_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 18 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_22_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 19 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_22_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_22_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 21 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_22_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 24 = (-22:ℤ) := by decide +kernel
private theorem lpChunk126_22_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 25 = (-42:ℤ) := by decide +kernel
private theorem lpChunk126_22_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 26 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_22_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 27 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_22_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 28 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_22_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 29 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_22_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 32 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_22_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 33 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_22_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_22_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 35 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_22_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 36 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_22_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 37 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_22_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 40 = (-22:ℤ) := by decide +kernel
private theorem lpChunk126_22_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 41 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_22_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 42 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_22_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 43 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_22_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 44 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_22_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 45 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_22_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 48 = (-22:ℤ) := by decide +kernel
private theorem lpChunk126_22_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 49 = (-37:ℤ) := by decide +kernel
private theorem lpChunk126_22_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 50 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_22_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 51 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_22_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 52 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_22_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 53 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_22_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_22_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 56 = (-41:ℤ) := by decide +kernel
private theorem lpChunk126_22_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 57 = (-48:ℤ) := by decide +kernel
private theorem lpChunk126_22_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 58 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_22_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 59 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_22_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 60 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_22_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 61 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_22_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 62 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_22_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_22 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_22 j.val = lpChunkClaim126_22[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_22_0
  · exact lpChunk126_22_1
  · exact lpChunk126_22_2
  · exact lpChunk126_22_3
  · exact lpChunk126_22_4
  · exact lpChunk126_22_5
  · exact lpChunk126_22_6
  · exact lpChunk126_22_7
  · exact lpChunk126_22_8
  · exact lpChunk126_22_9
  · exact lpChunk126_22_10
  · exact lpChunk126_22_11
  · exact lpChunk126_22_12
  · exact lpChunk126_22_13
  · exact lpChunk126_22_14
  · exact lpChunk126_22_15
  · exact lpChunk126_22_16
  · exact lpChunk126_22_17
  · exact lpChunk126_22_18
  · exact lpChunk126_22_19
  · exact lpChunk126_22_20
  · exact lpChunk126_22_21
  · exact lpChunk126_22_22
  · exact lpChunk126_22_23
  · exact lpChunk126_22_24
  · exact lpChunk126_22_25
  · exact lpChunk126_22_26
  · exact lpChunk126_22_27
  · exact lpChunk126_22_28
  · exact lpChunk126_22_29
  · exact lpChunk126_22_30
  · exact lpChunk126_22_31
  · exact lpChunk126_22_32
  · exact lpChunk126_22_33
  · exact lpChunk126_22_34
  · exact lpChunk126_22_35
  · exact lpChunk126_22_36
  · exact lpChunk126_22_37
  · exact lpChunk126_22_38
  · exact lpChunk126_22_39
  · exact lpChunk126_22_40
  · exact lpChunk126_22_41
  · exact lpChunk126_22_42
  · exact lpChunk126_22_43
  · exact lpChunk126_22_44
  · exact lpChunk126_22_45
  · exact lpChunk126_22_46
  · exact lpChunk126_22_47
  · exact lpChunk126_22_48
  · exact lpChunk126_22_49
  · exact lpChunk126_22_50
  · exact lpChunk126_22_51
  · exact lpChunk126_22_52
  · exact lpChunk126_22_53
  · exact lpChunk126_22_54
  · exact lpChunk126_22_55
  · exact lpChunk126_22_56
  · exact lpChunk126_22_57
  · exact lpChunk126_22_58
  · exact lpChunk126_22_59
  · exact lpChunk126_22_60
  · exact lpChunk126_22_61
  · exact lpChunk126_22_62
  · exact lpChunk126_22_63
def lpNode126_22 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_22 := .leaf lpCombo126_22
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_22 lpCombo126_22 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_22[j]!)
    (by decide +kernel) lpAll126_22 (by decide +kernel))

#print axioms lpNode126_22

end UnionClosedBoundary.FiniteMask
