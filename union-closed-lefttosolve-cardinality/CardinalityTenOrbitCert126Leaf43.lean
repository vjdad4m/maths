import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_43 : List ℤ := [-6, -4, -19, -18, -5, 0, -13, -1, -18, -13, -38, -20, -14, -3, -16, -1, -19, -14, -38, -19, -14, -1, -20, -1, -38, -16, -37, -16, -20, -1, -17, -1, -5, -1, -18, -2, -1, 0, -2, 0, -17, -2, -28, -2, -2, 0, -2, 0, -18, -2, -27, -2, -2, 0, -2, 0, -27, -2, -22, -2, -2, 0, -2, 0]
private theorem lpChunk126_43_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_43_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 1 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_43_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 2 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_43_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 3 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_43_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 4 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_43_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_43_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 6 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_43_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 7 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_43_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 8 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_43_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 9 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_43_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 10 = (-38:ℤ) := by decide +kernel
private theorem lpChunk126_43_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 11 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_43_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 12 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_43_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 13 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_43_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 14 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_43_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 15 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_43_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 16 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_43_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 17 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_43_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 18 = (-38:ℤ) := by decide +kernel
private theorem lpChunk126_43_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 19 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_43_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 20 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_43_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 21 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_43_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 22 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_43_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 23 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_43_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 24 = (-38:ℤ) := by decide +kernel
private theorem lpChunk126_43_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 25 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_43_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 26 = (-37:ℤ) := by decide +kernel
private theorem lpChunk126_43_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 27 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_43_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 28 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_43_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 29 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_43_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 30 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_43_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 31 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_43_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 32 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_43_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 33 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_43_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 34 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_43_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 35 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 36 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_43_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_43_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 38 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_43_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 40 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_43_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 42 = (-28:ℤ) := by decide +kernel
private theorem lpChunk126_43_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 43 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_43_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 46 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_43_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 48 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_43_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 50 = (-27:ℤ) := by decide +kernel
private theorem lpChunk126_43_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_43_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 54 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_43_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 56 = (-27:ℤ) := by decide +kernel
private theorem lpChunk126_43_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 57 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 58 = (-22:ℤ) := by decide +kernel
private theorem lpChunk126_43_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 59 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 60 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_43_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_43_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_43 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_43 j.val = lpChunkClaim126_43[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_43_0
  · exact lpChunk126_43_1
  · exact lpChunk126_43_2
  · exact lpChunk126_43_3
  · exact lpChunk126_43_4
  · exact lpChunk126_43_5
  · exact lpChunk126_43_6
  · exact lpChunk126_43_7
  · exact lpChunk126_43_8
  · exact lpChunk126_43_9
  · exact lpChunk126_43_10
  · exact lpChunk126_43_11
  · exact lpChunk126_43_12
  · exact lpChunk126_43_13
  · exact lpChunk126_43_14
  · exact lpChunk126_43_15
  · exact lpChunk126_43_16
  · exact lpChunk126_43_17
  · exact lpChunk126_43_18
  · exact lpChunk126_43_19
  · exact lpChunk126_43_20
  · exact lpChunk126_43_21
  · exact lpChunk126_43_22
  · exact lpChunk126_43_23
  · exact lpChunk126_43_24
  · exact lpChunk126_43_25
  · exact lpChunk126_43_26
  · exact lpChunk126_43_27
  · exact lpChunk126_43_28
  · exact lpChunk126_43_29
  · exact lpChunk126_43_30
  · exact lpChunk126_43_31
  · exact lpChunk126_43_32
  · exact lpChunk126_43_33
  · exact lpChunk126_43_34
  · exact lpChunk126_43_35
  · exact lpChunk126_43_36
  · exact lpChunk126_43_37
  · exact lpChunk126_43_38
  · exact lpChunk126_43_39
  · exact lpChunk126_43_40
  · exact lpChunk126_43_41
  · exact lpChunk126_43_42
  · exact lpChunk126_43_43
  · exact lpChunk126_43_44
  · exact lpChunk126_43_45
  · exact lpChunk126_43_46
  · exact lpChunk126_43_47
  · exact lpChunk126_43_48
  · exact lpChunk126_43_49
  · exact lpChunk126_43_50
  · exact lpChunk126_43_51
  · exact lpChunk126_43_52
  · exact lpChunk126_43_53
  · exact lpChunk126_43_54
  · exact lpChunk126_43_55
  · exact lpChunk126_43_56
  · exact lpChunk126_43_57
  · exact lpChunk126_43_58
  · exact lpChunk126_43_59
  · exact lpChunk126_43_60
  · exact lpChunk126_43_61
  · exact lpChunk126_43_62
  · exact lpChunk126_43_63
def lpNode126_43 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_43 := .leaf lpCombo126_43
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_43 lpCombo126_43 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_43[j]!)
    (by decide +kernel) lpAll126_43 (by decide +kernel))

#print axioms lpNode126_43

end UnionClosedBoundary.FiniteMask
