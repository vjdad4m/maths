import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_42 : List ℤ := [-4, -12, -6, -6, -4, -6, 0, 0, -4, -7, 0, 0, -1, 0, 0, 0, -24, -32, -19, -19, -20, -14, -5, -2, -19, -14, -5, -2, -5, -3, 0, 0, -23, -35, -19, -13, -19, -14, -5, -2, -20, -19, -5, -2, -4, -2, 0, 0, -59, -66, -45, -35, -38, -36, -13, -2, -38, -36, -8, -2, -10, -9, 0, 0]
private theorem lpChunk126_42_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_42_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 1 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_42_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 2 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_42_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 3 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_42_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_42_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 5 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_42_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 8 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_42_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 9 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_42_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 12 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_42_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 16 = (-24:ℤ) := by decide +kernel
private theorem lpChunk126_42_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 17 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_42_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 18 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_42_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 19 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_42_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 20 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_42_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 21 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_42_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 22 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_42_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 23 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_42_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 24 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_42_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 25 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_42_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 26 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_42_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_42_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 28 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_42_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 29 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_42_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 32 = (-23:ℤ) := by decide +kernel
private theorem lpChunk126_42_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 33 = (-35:ℤ) := by decide +kernel
private theorem lpChunk126_42_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 34 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_42_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 35 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_42_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 36 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_42_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 37 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_42_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 38 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_42_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 39 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_42_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 40 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_42_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 41 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_42_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 42 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_42_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 43 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_42_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 44 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_42_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_42_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 48 = (-59:ℤ) := by decide +kernel
private theorem lpChunk126_42_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 49 = (-66:ℤ) := by decide +kernel
private theorem lpChunk126_42_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 50 = (-45:ℤ) := by decide +kernel
private theorem lpChunk126_42_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 51 = (-35:ℤ) := by decide +kernel
private theorem lpChunk126_42_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 52 = (-38:ℤ) := by decide +kernel
private theorem lpChunk126_42_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 53 = (-36:ℤ) := by decide +kernel
private theorem lpChunk126_42_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 54 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_42_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 55 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_42_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 56 = (-38:ℤ) := by decide +kernel
private theorem lpChunk126_42_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 57 = (-36:ℤ) := by decide +kernel
private theorem lpChunk126_42_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 58 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_42_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 59 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_42_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 60 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_42_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 61 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_42_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_42_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_42 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_42 j.val = lpChunkClaim126_42[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_42_0
  · exact lpChunk126_42_1
  · exact lpChunk126_42_2
  · exact lpChunk126_42_3
  · exact lpChunk126_42_4
  · exact lpChunk126_42_5
  · exact lpChunk126_42_6
  · exact lpChunk126_42_7
  · exact lpChunk126_42_8
  · exact lpChunk126_42_9
  · exact lpChunk126_42_10
  · exact lpChunk126_42_11
  · exact lpChunk126_42_12
  · exact lpChunk126_42_13
  · exact lpChunk126_42_14
  · exact lpChunk126_42_15
  · exact lpChunk126_42_16
  · exact lpChunk126_42_17
  · exact lpChunk126_42_18
  · exact lpChunk126_42_19
  · exact lpChunk126_42_20
  · exact lpChunk126_42_21
  · exact lpChunk126_42_22
  · exact lpChunk126_42_23
  · exact lpChunk126_42_24
  · exact lpChunk126_42_25
  · exact lpChunk126_42_26
  · exact lpChunk126_42_27
  · exact lpChunk126_42_28
  · exact lpChunk126_42_29
  · exact lpChunk126_42_30
  · exact lpChunk126_42_31
  · exact lpChunk126_42_32
  · exact lpChunk126_42_33
  · exact lpChunk126_42_34
  · exact lpChunk126_42_35
  · exact lpChunk126_42_36
  · exact lpChunk126_42_37
  · exact lpChunk126_42_38
  · exact lpChunk126_42_39
  · exact lpChunk126_42_40
  · exact lpChunk126_42_41
  · exact lpChunk126_42_42
  · exact lpChunk126_42_43
  · exact lpChunk126_42_44
  · exact lpChunk126_42_45
  · exact lpChunk126_42_46
  · exact lpChunk126_42_47
  · exact lpChunk126_42_48
  · exact lpChunk126_42_49
  · exact lpChunk126_42_50
  · exact lpChunk126_42_51
  · exact lpChunk126_42_52
  · exact lpChunk126_42_53
  · exact lpChunk126_42_54
  · exact lpChunk126_42_55
  · exact lpChunk126_42_56
  · exact lpChunk126_42_57
  · exact lpChunk126_42_58
  · exact lpChunk126_42_59
  · exact lpChunk126_42_60
  · exact lpChunk126_42_61
  · exact lpChunk126_42_62
  · exact lpChunk126_42_63
def lpNode126_42 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_42 := .leaf lpCombo126_42
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_42 lpCombo126_42 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_42[j]!)
    (by decide +kernel) lpAll126_42 (by decide +kernel))

#print axioms lpNode126_42

end UnionClosedBoundary.FiniteMask
