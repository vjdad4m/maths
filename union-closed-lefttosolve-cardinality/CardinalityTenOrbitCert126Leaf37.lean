import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_37 : List ℤ := [0, -1, -3, -2, -2, -3, -9, -12, -1, -2, -10, -13, -6, -6, -13, -8, 0, 0, -4, -5, -2, -1, -6, -1, -2, -1, -6, -1, -6, -3, -11, -13, 0, 0, -4, -5, -2, -1, -6, -1, -2, -1, -6, -1, -7, -3, -12, -13, 0, 0, -3, -3, -2, -1, -5, -5, -2, -1, -5, -4, -2, 0, -4, -19]
private theorem lpChunk126_37_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_37_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 1 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_37_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 3 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_37_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_37_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 5 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_37_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 6 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_37_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 7 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_37_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_37_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 10 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_37_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 11 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_37_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 12 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_37_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 13 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_37_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 14 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_37_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 15 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_37_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_37_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_37_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 18 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_37_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 19 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_37_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_37_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 21 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 22 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_37_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 23 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 24 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_37_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 25 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 26 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_37_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 27 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 28 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_37_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 29 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_37_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 30 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_37_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 31 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_37_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_37_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_37_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 34 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_37_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 35 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_37_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_37_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 37 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 38 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_37_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 39 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 40 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_37_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 41 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 42 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_37_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 43 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 44 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_37_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 45 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_37_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 46 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_37_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 47 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_37_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_37_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_37_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_37_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_37_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_37_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 53 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 54 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_37_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 55 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_37_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_37_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 57 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_37_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 58 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_37_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 59 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_37_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 60 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_37_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_37_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 62 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_37_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 63 = (-19:ℤ) := by decide +kernel
private theorem lpAll126_37 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_37 j.val = lpChunkClaim126_37[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_37_0
  · exact lpChunk126_37_1
  · exact lpChunk126_37_2
  · exact lpChunk126_37_3
  · exact lpChunk126_37_4
  · exact lpChunk126_37_5
  · exact lpChunk126_37_6
  · exact lpChunk126_37_7
  · exact lpChunk126_37_8
  · exact lpChunk126_37_9
  · exact lpChunk126_37_10
  · exact lpChunk126_37_11
  · exact lpChunk126_37_12
  · exact lpChunk126_37_13
  · exact lpChunk126_37_14
  · exact lpChunk126_37_15
  · exact lpChunk126_37_16
  · exact lpChunk126_37_17
  · exact lpChunk126_37_18
  · exact lpChunk126_37_19
  · exact lpChunk126_37_20
  · exact lpChunk126_37_21
  · exact lpChunk126_37_22
  · exact lpChunk126_37_23
  · exact lpChunk126_37_24
  · exact lpChunk126_37_25
  · exact lpChunk126_37_26
  · exact lpChunk126_37_27
  · exact lpChunk126_37_28
  · exact lpChunk126_37_29
  · exact lpChunk126_37_30
  · exact lpChunk126_37_31
  · exact lpChunk126_37_32
  · exact lpChunk126_37_33
  · exact lpChunk126_37_34
  · exact lpChunk126_37_35
  · exact lpChunk126_37_36
  · exact lpChunk126_37_37
  · exact lpChunk126_37_38
  · exact lpChunk126_37_39
  · exact lpChunk126_37_40
  · exact lpChunk126_37_41
  · exact lpChunk126_37_42
  · exact lpChunk126_37_43
  · exact lpChunk126_37_44
  · exact lpChunk126_37_45
  · exact lpChunk126_37_46
  · exact lpChunk126_37_47
  · exact lpChunk126_37_48
  · exact lpChunk126_37_49
  · exact lpChunk126_37_50
  · exact lpChunk126_37_51
  · exact lpChunk126_37_52
  · exact lpChunk126_37_53
  · exact lpChunk126_37_54
  · exact lpChunk126_37_55
  · exact lpChunk126_37_56
  · exact lpChunk126_37_57
  · exact lpChunk126_37_58
  · exact lpChunk126_37_59
  · exact lpChunk126_37_60
  · exact lpChunk126_37_61
  · exact lpChunk126_37_62
  · exact lpChunk126_37_63
def lpNode126_37 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_37 := .leaf lpCombo126_37
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_37 lpCombo126_37 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_37[j]!)
    (by decide +kernel) lpAll126_37 (by decide +kernel))

#print axioms lpNode126_37

end UnionClosedBoundary.FiniteMask
