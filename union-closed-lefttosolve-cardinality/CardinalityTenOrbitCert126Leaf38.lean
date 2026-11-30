import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_38 : List ℤ := [-4, -9, -10, -23, -9, -12, -11, -15, -9, -12, -11, -14, -20, -14, -14, -12, -8, -8, -9, -12, -9, -7, -7, -2, -9, -7, -7, -2, -11, -5, -4, -2, -8, -9, -9, -12, -9, -7, -7, -2, -9, -7, -7, -2, -11, -5, -3, -3, -3, -2, -2, 0, -2, 0, 0, 0, -2, 0, -1, 0, -1, 0, 0, 0]
private theorem lpChunk126_38_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_38_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 1 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_38_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 2 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_38_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 3 = (-23:ℤ) := by decide +kernel
private theorem lpChunk126_38_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_38_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 5 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_38_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 6 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_38_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 7 = (-15:ℤ) := by decide +kernel
private theorem lpChunk126_38_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 8 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_38_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 9 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_38_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 10 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_38_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 11 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_38_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 12 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_38_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 13 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_38_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 14 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_38_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 15 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_38_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 16 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_38_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 17 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_38_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 18 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_38_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 19 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_38_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 20 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_38_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 21 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_38_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 22 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_38_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 23 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_38_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 24 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_38_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 25 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_38_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 26 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_38_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_38_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 28 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_38_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 29 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_38_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 30 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_38_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 31 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_38_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 32 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_38_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 33 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_38_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 34 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_38_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 35 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_38_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 36 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_38_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 37 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_38_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 38 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_38_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 39 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_38_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 40 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_38_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 41 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_38_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 42 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_38_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 43 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_38_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 44 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_38_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 45 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_38_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 46 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_38_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 47 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_38_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 48 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_38_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_38_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_38_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_38_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_38_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_38_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_38_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_38_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_38_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_38_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_38_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_38_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_38_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_38_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_38_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_38 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_38 j.val = lpChunkClaim126_38[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_38_0
  · exact lpChunk126_38_1
  · exact lpChunk126_38_2
  · exact lpChunk126_38_3
  · exact lpChunk126_38_4
  · exact lpChunk126_38_5
  · exact lpChunk126_38_6
  · exact lpChunk126_38_7
  · exact lpChunk126_38_8
  · exact lpChunk126_38_9
  · exact lpChunk126_38_10
  · exact lpChunk126_38_11
  · exact lpChunk126_38_12
  · exact lpChunk126_38_13
  · exact lpChunk126_38_14
  · exact lpChunk126_38_15
  · exact lpChunk126_38_16
  · exact lpChunk126_38_17
  · exact lpChunk126_38_18
  · exact lpChunk126_38_19
  · exact lpChunk126_38_20
  · exact lpChunk126_38_21
  · exact lpChunk126_38_22
  · exact lpChunk126_38_23
  · exact lpChunk126_38_24
  · exact lpChunk126_38_25
  · exact lpChunk126_38_26
  · exact lpChunk126_38_27
  · exact lpChunk126_38_28
  · exact lpChunk126_38_29
  · exact lpChunk126_38_30
  · exact lpChunk126_38_31
  · exact lpChunk126_38_32
  · exact lpChunk126_38_33
  · exact lpChunk126_38_34
  · exact lpChunk126_38_35
  · exact lpChunk126_38_36
  · exact lpChunk126_38_37
  · exact lpChunk126_38_38
  · exact lpChunk126_38_39
  · exact lpChunk126_38_40
  · exact lpChunk126_38_41
  · exact lpChunk126_38_42
  · exact lpChunk126_38_43
  · exact lpChunk126_38_44
  · exact lpChunk126_38_45
  · exact lpChunk126_38_46
  · exact lpChunk126_38_47
  · exact lpChunk126_38_48
  · exact lpChunk126_38_49
  · exact lpChunk126_38_50
  · exact lpChunk126_38_51
  · exact lpChunk126_38_52
  · exact lpChunk126_38_53
  · exact lpChunk126_38_54
  · exact lpChunk126_38_55
  · exact lpChunk126_38_56
  · exact lpChunk126_38_57
  · exact lpChunk126_38_58
  · exact lpChunk126_38_59
  · exact lpChunk126_38_60
  · exact lpChunk126_38_61
  · exact lpChunk126_38_62
  · exact lpChunk126_38_63
def lpNode126_38 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_38 := .leaf lpCombo126_38
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_38 lpCombo126_38 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_38[j]!)
    (by decide +kernel) lpAll126_38 (by decide +kernel))

#print axioms lpNode126_38

end UnionClosedBoundary.FiniteMask
