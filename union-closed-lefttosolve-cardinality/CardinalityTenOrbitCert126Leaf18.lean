import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_18 : List ℤ := [-3, -6, -6, -12, -6, -12, -12, -9, -11, -18, -19, -12, -18, -12, -12, -11, -2, -3, -3, -3, -3, -3, -3, -1, -8, -5, -5, -3, -5, -3, -3, 0, -2, -3, -3, -3, -3, -3, -3, -1, -8, -5, -5, -3, -5, -3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk126_18_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 1 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_18_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 2 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_18_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 3 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_18_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 4 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_18_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 5 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_18_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 6 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_18_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 7 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_18_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 8 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_18_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 9 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_18_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 10 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_18_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 11 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_18_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 12 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_18_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 13 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_18_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 14 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_18_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 15 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_18_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 16 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_18_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 17 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 18 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 19 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 20 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 21 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 22 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 23 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_18_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 24 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_18_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 25 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_18_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 26 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_18_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 27 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 28 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_18_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 29 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 30 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 32 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_18_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 33 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 36 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 37 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 38 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 39 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_18_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 40 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_18_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 41 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_18_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 42 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_18_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 43 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 44 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_18_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 45 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 46 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_18_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_18_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_18_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_18 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_18 j.val = lpChunkClaim126_18[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_18_0
  · exact lpChunk126_18_1
  · exact lpChunk126_18_2
  · exact lpChunk126_18_3
  · exact lpChunk126_18_4
  · exact lpChunk126_18_5
  · exact lpChunk126_18_6
  · exact lpChunk126_18_7
  · exact lpChunk126_18_8
  · exact lpChunk126_18_9
  · exact lpChunk126_18_10
  · exact lpChunk126_18_11
  · exact lpChunk126_18_12
  · exact lpChunk126_18_13
  · exact lpChunk126_18_14
  · exact lpChunk126_18_15
  · exact lpChunk126_18_16
  · exact lpChunk126_18_17
  · exact lpChunk126_18_18
  · exact lpChunk126_18_19
  · exact lpChunk126_18_20
  · exact lpChunk126_18_21
  · exact lpChunk126_18_22
  · exact lpChunk126_18_23
  · exact lpChunk126_18_24
  · exact lpChunk126_18_25
  · exact lpChunk126_18_26
  · exact lpChunk126_18_27
  · exact lpChunk126_18_28
  · exact lpChunk126_18_29
  · exact lpChunk126_18_30
  · exact lpChunk126_18_31
  · exact lpChunk126_18_32
  · exact lpChunk126_18_33
  · exact lpChunk126_18_34
  · exact lpChunk126_18_35
  · exact lpChunk126_18_36
  · exact lpChunk126_18_37
  · exact lpChunk126_18_38
  · exact lpChunk126_18_39
  · exact lpChunk126_18_40
  · exact lpChunk126_18_41
  · exact lpChunk126_18_42
  · exact lpChunk126_18_43
  · exact lpChunk126_18_44
  · exact lpChunk126_18_45
  · exact lpChunk126_18_46
  · exact lpChunk126_18_47
  · exact lpChunk126_18_48
  · exact lpChunk126_18_49
  · exact lpChunk126_18_50
  · exact lpChunk126_18_51
  · exact lpChunk126_18_52
  · exact lpChunk126_18_53
  · exact lpChunk126_18_54
  · exact lpChunk126_18_55
  · exact lpChunk126_18_56
  · exact lpChunk126_18_57
  · exact lpChunk126_18_58
  · exact lpChunk126_18_59
  · exact lpChunk126_18_60
  · exact lpChunk126_18_61
  · exact lpChunk126_18_62
  · exact lpChunk126_18_63
def lpNode126_18 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_18 := .leaf lpCombo126_18
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_18 lpCombo126_18 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_18[j]!)
    (by decide +kernel) lpAll126_18 (by decide +kernel))

#print axioms lpNode126_18

end UnionClosedBoundary.FiniteMask
