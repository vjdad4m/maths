import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_24 : List ℤ := [0, 0, -1, -1, -1, -1, -4, -25, -1, -12, 0, -22, -4, -22, -1, -31, 0, 0, -2, -1, -2, -2, -5, -24, -2, -14, 0, -19, 0, -19, -2, -33, 0, 0, -2, -2, -1, -5, -5, -24, 0, -14, 0, -20, 0, -20, -2, -32, 0, -6, -2, -2, -2, -2, -6, -27, -3, -15, 0, -9, 0, -10, -2, -88]
private theorem lpChunk126_24_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 2 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_24_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 3 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_24_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 4 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_24_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 5 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_24_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 6 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_24_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 7 = (-25:ℤ) := by decide +kernel
private theorem lpChunk126_24_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_24_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 9 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_24_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 11 = (-22:ℤ) := by decide +kernel
private theorem lpChunk126_24_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 12 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_24_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 13 = (-22:ℤ) := by decide +kernel
private theorem lpChunk126_24_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 14 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_24_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 15 = (-31:ℤ) := by decide +kernel
private theorem lpChunk126_24_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 18 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 19 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_24_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 21 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 22 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_24_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 23 = (-24:ℤ) := by decide +kernel
private theorem lpChunk126_24_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 24 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 25 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_24_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 27 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_24_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 29 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_24_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 30 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 31 = (-33:ℤ) := by decide +kernel
private theorem lpChunk126_24_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 34 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 35 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 36 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_24_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 37 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_24_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 38 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_24_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 39 = (-24:ℤ) := by decide +kernel
private theorem lpChunk126_24_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 41 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_24_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 43 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_24_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 45 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_24_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 46 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 47 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_24_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 49 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_24_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 54 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_24_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 55 = (-27:ℤ) := by decide +kernel
private theorem lpChunk126_24_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_24_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 57 = (-15:ℤ) := by decide +kernel
private theorem lpChunk126_24_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 59 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_24_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_24_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 61 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_24_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_24_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 63 = (-88:ℤ) := by decide +kernel
private theorem lpAll126_24 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_24 j.val = lpChunkClaim126_24[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_24_0
  · exact lpChunk126_24_1
  · exact lpChunk126_24_2
  · exact lpChunk126_24_3
  · exact lpChunk126_24_4
  · exact lpChunk126_24_5
  · exact lpChunk126_24_6
  · exact lpChunk126_24_7
  · exact lpChunk126_24_8
  · exact lpChunk126_24_9
  · exact lpChunk126_24_10
  · exact lpChunk126_24_11
  · exact lpChunk126_24_12
  · exact lpChunk126_24_13
  · exact lpChunk126_24_14
  · exact lpChunk126_24_15
  · exact lpChunk126_24_16
  · exact lpChunk126_24_17
  · exact lpChunk126_24_18
  · exact lpChunk126_24_19
  · exact lpChunk126_24_20
  · exact lpChunk126_24_21
  · exact lpChunk126_24_22
  · exact lpChunk126_24_23
  · exact lpChunk126_24_24
  · exact lpChunk126_24_25
  · exact lpChunk126_24_26
  · exact lpChunk126_24_27
  · exact lpChunk126_24_28
  · exact lpChunk126_24_29
  · exact lpChunk126_24_30
  · exact lpChunk126_24_31
  · exact lpChunk126_24_32
  · exact lpChunk126_24_33
  · exact lpChunk126_24_34
  · exact lpChunk126_24_35
  · exact lpChunk126_24_36
  · exact lpChunk126_24_37
  · exact lpChunk126_24_38
  · exact lpChunk126_24_39
  · exact lpChunk126_24_40
  · exact lpChunk126_24_41
  · exact lpChunk126_24_42
  · exact lpChunk126_24_43
  · exact lpChunk126_24_44
  · exact lpChunk126_24_45
  · exact lpChunk126_24_46
  · exact lpChunk126_24_47
  · exact lpChunk126_24_48
  · exact lpChunk126_24_49
  · exact lpChunk126_24_50
  · exact lpChunk126_24_51
  · exact lpChunk126_24_52
  · exact lpChunk126_24_53
  · exact lpChunk126_24_54
  · exact lpChunk126_24_55
  · exact lpChunk126_24_56
  · exact lpChunk126_24_57
  · exact lpChunk126_24_58
  · exact lpChunk126_24_59
  · exact lpChunk126_24_60
  · exact lpChunk126_24_61
  · exact lpChunk126_24_62
  · exact lpChunk126_24_63
def lpNode126_24 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_24 := .leaf lpCombo126_24
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_24 lpCombo126_24 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_24[j]!)
    (by decide +kernel) lpAll126_24 (by decide +kernel))

#print axioms lpNode126_24

end UnionClosedBoundary.FiniteMask
