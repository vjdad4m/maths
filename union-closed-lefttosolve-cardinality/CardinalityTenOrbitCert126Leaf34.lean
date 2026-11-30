import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_34 : List ℤ := [0, 0, 0, -5, -2, -13, -13, -32, 0, 0, 0, -5, -5, -9, -9, -12, 0, 0, 0, -6, -5, -9, -9, -12, 0, -2, -2, -5, -7, -7, -7, -14, 0, 0, 0, -6, -5, -9, -9, -12, 0, -2, -2, -5, -7, -8, -8, -13, 0, -2, -2, -5, -7, -8, -8, -13, 0, -1, -1, -9, -11, -9, -11, -58]
private theorem lpChunk126_34_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 3 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_34_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_34_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 5 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_34_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 6 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_34_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 7 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_34_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 11 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_34_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 12 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_34_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 13 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_34_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 14 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_34_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 15 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_34_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 19 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_34_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 20 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_34_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 21 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_34_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 22 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_34_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 23 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_34_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_34_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 26 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_34_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 27 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_34_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 28 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_34_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 29 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_34_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 30 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_34_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 31 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_34_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 35 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_34_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 36 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_34_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 37 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_34_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 38 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_34_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 39 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_34_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_34_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 42 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_34_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 43 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_34_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 44 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_34_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 45 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_34_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 46 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_34_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 47 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_34_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_34_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_34_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 51 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_34_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 52 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_34_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 53 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_34_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 54 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_34_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 55 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_34_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_34_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 57 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_34_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_34_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 59 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_34_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 60 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_34_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 61 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_34_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 62 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_34_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 63 = (-58:ℤ) := by decide +kernel
private theorem lpAll126_34 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_34 j.val = lpChunkClaim126_34[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_34_0
  · exact lpChunk126_34_1
  · exact lpChunk126_34_2
  · exact lpChunk126_34_3
  · exact lpChunk126_34_4
  · exact lpChunk126_34_5
  · exact lpChunk126_34_6
  · exact lpChunk126_34_7
  · exact lpChunk126_34_8
  · exact lpChunk126_34_9
  · exact lpChunk126_34_10
  · exact lpChunk126_34_11
  · exact lpChunk126_34_12
  · exact lpChunk126_34_13
  · exact lpChunk126_34_14
  · exact lpChunk126_34_15
  · exact lpChunk126_34_16
  · exact lpChunk126_34_17
  · exact lpChunk126_34_18
  · exact lpChunk126_34_19
  · exact lpChunk126_34_20
  · exact lpChunk126_34_21
  · exact lpChunk126_34_22
  · exact lpChunk126_34_23
  · exact lpChunk126_34_24
  · exact lpChunk126_34_25
  · exact lpChunk126_34_26
  · exact lpChunk126_34_27
  · exact lpChunk126_34_28
  · exact lpChunk126_34_29
  · exact lpChunk126_34_30
  · exact lpChunk126_34_31
  · exact lpChunk126_34_32
  · exact lpChunk126_34_33
  · exact lpChunk126_34_34
  · exact lpChunk126_34_35
  · exact lpChunk126_34_36
  · exact lpChunk126_34_37
  · exact lpChunk126_34_38
  · exact lpChunk126_34_39
  · exact lpChunk126_34_40
  · exact lpChunk126_34_41
  · exact lpChunk126_34_42
  · exact lpChunk126_34_43
  · exact lpChunk126_34_44
  · exact lpChunk126_34_45
  · exact lpChunk126_34_46
  · exact lpChunk126_34_47
  · exact lpChunk126_34_48
  · exact lpChunk126_34_49
  · exact lpChunk126_34_50
  · exact lpChunk126_34_51
  · exact lpChunk126_34_52
  · exact lpChunk126_34_53
  · exact lpChunk126_34_54
  · exact lpChunk126_34_55
  · exact lpChunk126_34_56
  · exact lpChunk126_34_57
  · exact lpChunk126_34_58
  · exact lpChunk126_34_59
  · exact lpChunk126_34_60
  · exact lpChunk126_34_61
  · exact lpChunk126_34_62
  · exact lpChunk126_34_63
def lpNode126_34 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_34 := .leaf lpCombo126_34
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_34 lpCombo126_34 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_34[j]!)
    (by decide +kernel) lpAll126_34 (by decide +kernel))

#print axioms lpNode126_34

end UnionClosedBoundary.FiniteMask
