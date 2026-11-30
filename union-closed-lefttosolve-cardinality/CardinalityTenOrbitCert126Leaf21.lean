import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_21 : List ℤ := [-7, -14, -10, -7, -10, -7, -3, 0, -16, -14, -10, -1, -11, -1, -1, 0, -16, -13, -9, -1, -9, -1, -1, 0, -19, -10, -6, 0, -6, 0, 0, 0, -26, -32, -28, -14, -28, -13, -9, 0, -42, -26, -18, -2, -19, -2, -3, 0, -42, -26, -19, -2, -19, -3, -3, 0, -36, -13, -8, 0, -8, 0, 0, 0]
private theorem lpChunk126_21_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 0 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_21_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 1 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_21_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 2 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_21_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 3 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_21_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 4 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_21_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 5 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_21_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 6 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_21_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 8 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_21_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 9 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_21_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 10 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_21_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 11 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_21_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 12 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_21_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 13 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_21_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 14 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_21_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 16 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_21_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 17 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_21_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 18 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_21_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 19 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_21_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 20 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_21_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 21 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_21_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 22 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_21_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 24 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_21_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 25 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_21_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 26 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_21_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 28 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_21_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 32 = (-26:ℤ) := by decide +kernel
private theorem lpChunk126_21_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 33 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_21_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 34 = (-28:ℤ) := by decide +kernel
private theorem lpChunk126_21_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 35 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_21_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 36 = (-28:ℤ) := by decide +kernel
private theorem lpChunk126_21_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 37 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_21_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 38 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_21_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 40 = (-42:ℤ) := by decide +kernel
private theorem lpChunk126_21_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 41 = (-26:ℤ) := by decide +kernel
private theorem lpChunk126_21_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 42 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_21_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 43 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_21_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 44 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_21_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_21_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 46 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_21_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 48 = (-42:ℤ) := by decide +kernel
private theorem lpChunk126_21_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 49 = (-26:ℤ) := by decide +kernel
private theorem lpChunk126_21_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 50 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_21_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_21_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 52 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_21_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 53 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_21_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 54 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_21_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 56 = (-36:ℤ) := by decide +kernel
private theorem lpChunk126_21_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 57 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_21_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 58 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_21_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_21_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_21_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_21 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_21 j.val = lpChunkClaim126_21[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_21_0
  · exact lpChunk126_21_1
  · exact lpChunk126_21_2
  · exact lpChunk126_21_3
  · exact lpChunk126_21_4
  · exact lpChunk126_21_5
  · exact lpChunk126_21_6
  · exact lpChunk126_21_7
  · exact lpChunk126_21_8
  · exact lpChunk126_21_9
  · exact lpChunk126_21_10
  · exact lpChunk126_21_11
  · exact lpChunk126_21_12
  · exact lpChunk126_21_13
  · exact lpChunk126_21_14
  · exact lpChunk126_21_15
  · exact lpChunk126_21_16
  · exact lpChunk126_21_17
  · exact lpChunk126_21_18
  · exact lpChunk126_21_19
  · exact lpChunk126_21_20
  · exact lpChunk126_21_21
  · exact lpChunk126_21_22
  · exact lpChunk126_21_23
  · exact lpChunk126_21_24
  · exact lpChunk126_21_25
  · exact lpChunk126_21_26
  · exact lpChunk126_21_27
  · exact lpChunk126_21_28
  · exact lpChunk126_21_29
  · exact lpChunk126_21_30
  · exact lpChunk126_21_31
  · exact lpChunk126_21_32
  · exact lpChunk126_21_33
  · exact lpChunk126_21_34
  · exact lpChunk126_21_35
  · exact lpChunk126_21_36
  · exact lpChunk126_21_37
  · exact lpChunk126_21_38
  · exact lpChunk126_21_39
  · exact lpChunk126_21_40
  · exact lpChunk126_21_41
  · exact lpChunk126_21_42
  · exact lpChunk126_21_43
  · exact lpChunk126_21_44
  · exact lpChunk126_21_45
  · exact lpChunk126_21_46
  · exact lpChunk126_21_47
  · exact lpChunk126_21_48
  · exact lpChunk126_21_49
  · exact lpChunk126_21_50
  · exact lpChunk126_21_51
  · exact lpChunk126_21_52
  · exact lpChunk126_21_53
  · exact lpChunk126_21_54
  · exact lpChunk126_21_55
  · exact lpChunk126_21_56
  · exact lpChunk126_21_57
  · exact lpChunk126_21_58
  · exact lpChunk126_21_59
  · exact lpChunk126_21_60
  · exact lpChunk126_21_61
  · exact lpChunk126_21_62
  · exact lpChunk126_21_63
def lpNode126_21 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_21 := .leaf lpCombo126_21
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_21 lpCombo126_21 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_21[j]!)
    (by decide +kernel) lpAll126_21 (by decide +kernel))

#print axioms lpNode126_21

end UnionClosedBoundary.FiniteMask
