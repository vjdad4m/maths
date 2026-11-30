import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_19 : List ℤ := [0, 0, 0, -15, 0, -15, -15, -48, 0, 0, 0, -5, 0, -5, -5, -24, 0, 0, 0, -5, 0, -5, -5, -23, 0, 0, 0, -1, 0, -1, -1, -7, 0, -5, -5, -32, -5, -32, -32, -62, 0, -2, -2, -12, -2, -12, -12, -34, 0, -2, -2, -12, -2, -12, -12, -33, 0, 0, 0, -3, 0, -3, -3, -23]
private theorem lpChunk126_19_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 3 = (-15:ℤ) := by decide +kernel
private theorem lpChunk126_19_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 5 = (-15:ℤ) := by decide +kernel
private theorem lpChunk126_19_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 6 = (-15:ℤ) := by decide +kernel
private theorem lpChunk126_19_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 7 = (-48:ℤ) := by decide +kernel
private theorem lpChunk126_19_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 11 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_19_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 13 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_19_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 14 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_19_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 15 = (-24:ℤ) := by decide +kernel
private theorem lpChunk126_19_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 19 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_19_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 21 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_19_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 22 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_19_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 23 = (-23:ℤ) := by decide +kernel
private theorem lpChunk126_19_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 27 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_19_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 29 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_19_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 30 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_19_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 31 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_19_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 33 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_19_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 34 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_19_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 35 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_19_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 36 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_19_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 37 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_19_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 38 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_19_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 39 = (-62:ℤ) := by decide +kernel
private theorem lpChunk126_19_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_19_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 42 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_19_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 43 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_19_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_19_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 45 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_19_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 46 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_19_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 47 = (-34:ℤ) := by decide +kernel
private theorem lpChunk126_19_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_19_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_19_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 51 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_19_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_19_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 53 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_19_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 54 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_19_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 55 = (-33:ℤ) := by decide +kernel
private theorem lpChunk126_19_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 59 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_19_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_19_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 61 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_19_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 62 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_19_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 63 = (-23:ℤ) := by decide +kernel
private theorem lpAll126_19 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_19 j.val = lpChunkClaim126_19[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_19_0
  · exact lpChunk126_19_1
  · exact lpChunk126_19_2
  · exact lpChunk126_19_3
  · exact lpChunk126_19_4
  · exact lpChunk126_19_5
  · exact lpChunk126_19_6
  · exact lpChunk126_19_7
  · exact lpChunk126_19_8
  · exact lpChunk126_19_9
  · exact lpChunk126_19_10
  · exact lpChunk126_19_11
  · exact lpChunk126_19_12
  · exact lpChunk126_19_13
  · exact lpChunk126_19_14
  · exact lpChunk126_19_15
  · exact lpChunk126_19_16
  · exact lpChunk126_19_17
  · exact lpChunk126_19_18
  · exact lpChunk126_19_19
  · exact lpChunk126_19_20
  · exact lpChunk126_19_21
  · exact lpChunk126_19_22
  · exact lpChunk126_19_23
  · exact lpChunk126_19_24
  · exact lpChunk126_19_25
  · exact lpChunk126_19_26
  · exact lpChunk126_19_27
  · exact lpChunk126_19_28
  · exact lpChunk126_19_29
  · exact lpChunk126_19_30
  · exact lpChunk126_19_31
  · exact lpChunk126_19_32
  · exact lpChunk126_19_33
  · exact lpChunk126_19_34
  · exact lpChunk126_19_35
  · exact lpChunk126_19_36
  · exact lpChunk126_19_37
  · exact lpChunk126_19_38
  · exact lpChunk126_19_39
  · exact lpChunk126_19_40
  · exact lpChunk126_19_41
  · exact lpChunk126_19_42
  · exact lpChunk126_19_43
  · exact lpChunk126_19_44
  · exact lpChunk126_19_45
  · exact lpChunk126_19_46
  · exact lpChunk126_19_47
  · exact lpChunk126_19_48
  · exact lpChunk126_19_49
  · exact lpChunk126_19_50
  · exact lpChunk126_19_51
  · exact lpChunk126_19_52
  · exact lpChunk126_19_53
  · exact lpChunk126_19_54
  · exact lpChunk126_19_55
  · exact lpChunk126_19_56
  · exact lpChunk126_19_57
  · exact lpChunk126_19_58
  · exact lpChunk126_19_59
  · exact lpChunk126_19_60
  · exact lpChunk126_19_61
  · exact lpChunk126_19_62
  · exact lpChunk126_19_63
def lpNode126_19 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_19 := .leaf lpCombo126_19
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_19 lpCombo126_19 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_19[j]!)
    (by decide +kernel) lpAll126_19 (by decide +kernel))

#print axioms lpNode126_19

end UnionClosedBoundary.FiniteMask
