import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_45 : List ℤ := [0, -8, -7, -24, -8, -16, -15, -38, -8, -14, -15, -39, -26, -34, -35, -29, -1, -3, -4, -9, -4, -9, -8, -20, -3, -9, -10, -19, -10, -11, -10, -20, -1, -3, -3, -9, -2, -9, -10, -20, -3, -9, -9, -20, -10, -11, -10, -21, 0, 0, 0, -1, 0, -1, -1, -4, 0, -1, -1, -4, 0, 0, -6, 0]
private theorem lpChunk126_45_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_45_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 1 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_45_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 2 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_45_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 3 = (-24:ℤ) := by decide +kernel
private theorem lpChunk126_45_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 4 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_45_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 5 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_45_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 6 = (-15:ℤ) := by decide +kernel
private theorem lpChunk126_45_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 7 = (-38:ℤ) := by decide +kernel
private theorem lpChunk126_45_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 8 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_45_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 9 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_45_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 10 = (-15:ℤ) := by decide +kernel
private theorem lpChunk126_45_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 11 = (-39:ℤ) := by decide +kernel
private theorem lpChunk126_45_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 12 = (-26:ℤ) := by decide +kernel
private theorem lpChunk126_45_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 13 = (-34:ℤ) := by decide +kernel
private theorem lpChunk126_45_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 14 = (-35:ℤ) := by decide +kernel
private theorem lpChunk126_45_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 15 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_45_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_45_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 17 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_45_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 18 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_45_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 19 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_45_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 20 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_45_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 21 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_45_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 22 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_45_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 23 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_45_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_45_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 25 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_45_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 26 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_45_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 27 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_45_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 28 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_45_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 29 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_45_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 30 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_45_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 31 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_45_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_45_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 33 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_45_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_45_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 35 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_45_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_45_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 37 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_45_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 38 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_45_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 39 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_45_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 40 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_45_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 41 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_45_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 42 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_45_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 43 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_45_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 44 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_45_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 45 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_45_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 46 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_45_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 47 = (-21:ℤ) := by decide +kernel
private theorem lpChunk126_45_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_45_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_45_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_45_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_45_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_45_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 53 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_45_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 54 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_45_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 55 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_45_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_45_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 57 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_45_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_45_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 59 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_45_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_45_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_45_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 62 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_45_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_45 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_45 j.val = lpChunkClaim126_45[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_45_0
  · exact lpChunk126_45_1
  · exact lpChunk126_45_2
  · exact lpChunk126_45_3
  · exact lpChunk126_45_4
  · exact lpChunk126_45_5
  · exact lpChunk126_45_6
  · exact lpChunk126_45_7
  · exact lpChunk126_45_8
  · exact lpChunk126_45_9
  · exact lpChunk126_45_10
  · exact lpChunk126_45_11
  · exact lpChunk126_45_12
  · exact lpChunk126_45_13
  · exact lpChunk126_45_14
  · exact lpChunk126_45_15
  · exact lpChunk126_45_16
  · exact lpChunk126_45_17
  · exact lpChunk126_45_18
  · exact lpChunk126_45_19
  · exact lpChunk126_45_20
  · exact lpChunk126_45_21
  · exact lpChunk126_45_22
  · exact lpChunk126_45_23
  · exact lpChunk126_45_24
  · exact lpChunk126_45_25
  · exact lpChunk126_45_26
  · exact lpChunk126_45_27
  · exact lpChunk126_45_28
  · exact lpChunk126_45_29
  · exact lpChunk126_45_30
  · exact lpChunk126_45_31
  · exact lpChunk126_45_32
  · exact lpChunk126_45_33
  · exact lpChunk126_45_34
  · exact lpChunk126_45_35
  · exact lpChunk126_45_36
  · exact lpChunk126_45_37
  · exact lpChunk126_45_38
  · exact lpChunk126_45_39
  · exact lpChunk126_45_40
  · exact lpChunk126_45_41
  · exact lpChunk126_45_42
  · exact lpChunk126_45_43
  · exact lpChunk126_45_44
  · exact lpChunk126_45_45
  · exact lpChunk126_45_46
  · exact lpChunk126_45_47
  · exact lpChunk126_45_48
  · exact lpChunk126_45_49
  · exact lpChunk126_45_50
  · exact lpChunk126_45_51
  · exact lpChunk126_45_52
  · exact lpChunk126_45_53
  · exact lpChunk126_45_54
  · exact lpChunk126_45_55
  · exact lpChunk126_45_56
  · exact lpChunk126_45_57
  · exact lpChunk126_45_58
  · exact lpChunk126_45_59
  · exact lpChunk126_45_60
  · exact lpChunk126_45_61
  · exact lpChunk126_45_62
  · exact lpChunk126_45_63
def lpNode126_45 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_45 := .leaf lpCombo126_45
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_45 lpCombo126_45 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_45[j]!)
    (by decide +kernel) lpAll126_45 (by decide +kernel))

#print axioms lpNode126_45

end UnionClosedBoundary.FiniteMask
