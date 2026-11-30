import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_17 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, -14, -14, -5, -14, -5, -5, -1, 0, 0, 0, 0, 0, 0, 0, 0, -16, -14, -14, -5, -14, -5, -5, -1, -16, -14, -14, -5, -14, -5, -5, -1, -58, -54, -46, -44, -46, -26, -34, -57]
private theorem lpChunk126_17_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 24 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_17_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 25 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_17_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 26 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_17_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 27 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_17_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 28 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_17_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 29 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_17_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 30 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_17_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 31 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_17_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_17_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 40 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_17_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 41 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_17_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 42 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_17_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 43 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_17_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 44 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_17_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 45 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_17_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 46 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_17_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 47 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_17_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 48 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_17_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 49 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_17_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 50 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_17_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 51 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_17_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 52 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_17_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 53 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_17_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 54 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_17_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 55 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_17_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 56 = (-58:ℤ) := by decide +kernel
private theorem lpChunk126_17_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 57 = (-54:ℤ) := by decide +kernel
private theorem lpChunk126_17_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 58 = (-46:ℤ) := by decide +kernel
private theorem lpChunk126_17_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 59 = (-44:ℤ) := by decide +kernel
private theorem lpChunk126_17_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 60 = (-46:ℤ) := by decide +kernel
private theorem lpChunk126_17_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 61 = (-26:ℤ) := by decide +kernel
private theorem lpChunk126_17_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 62 = (-34:ℤ) := by decide +kernel
private theorem lpChunk126_17_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 63 = (-57:ℤ) := by decide +kernel
private theorem lpAll126_17 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_17 j.val = lpChunkClaim126_17[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_17_0
  · exact lpChunk126_17_1
  · exact lpChunk126_17_2
  · exact lpChunk126_17_3
  · exact lpChunk126_17_4
  · exact lpChunk126_17_5
  · exact lpChunk126_17_6
  · exact lpChunk126_17_7
  · exact lpChunk126_17_8
  · exact lpChunk126_17_9
  · exact lpChunk126_17_10
  · exact lpChunk126_17_11
  · exact lpChunk126_17_12
  · exact lpChunk126_17_13
  · exact lpChunk126_17_14
  · exact lpChunk126_17_15
  · exact lpChunk126_17_16
  · exact lpChunk126_17_17
  · exact lpChunk126_17_18
  · exact lpChunk126_17_19
  · exact lpChunk126_17_20
  · exact lpChunk126_17_21
  · exact lpChunk126_17_22
  · exact lpChunk126_17_23
  · exact lpChunk126_17_24
  · exact lpChunk126_17_25
  · exact lpChunk126_17_26
  · exact lpChunk126_17_27
  · exact lpChunk126_17_28
  · exact lpChunk126_17_29
  · exact lpChunk126_17_30
  · exact lpChunk126_17_31
  · exact lpChunk126_17_32
  · exact lpChunk126_17_33
  · exact lpChunk126_17_34
  · exact lpChunk126_17_35
  · exact lpChunk126_17_36
  · exact lpChunk126_17_37
  · exact lpChunk126_17_38
  · exact lpChunk126_17_39
  · exact lpChunk126_17_40
  · exact lpChunk126_17_41
  · exact lpChunk126_17_42
  · exact lpChunk126_17_43
  · exact lpChunk126_17_44
  · exact lpChunk126_17_45
  · exact lpChunk126_17_46
  · exact lpChunk126_17_47
  · exact lpChunk126_17_48
  · exact lpChunk126_17_49
  · exact lpChunk126_17_50
  · exact lpChunk126_17_51
  · exact lpChunk126_17_52
  · exact lpChunk126_17_53
  · exact lpChunk126_17_54
  · exact lpChunk126_17_55
  · exact lpChunk126_17_56
  · exact lpChunk126_17_57
  · exact lpChunk126_17_58
  · exact lpChunk126_17_59
  · exact lpChunk126_17_60
  · exact lpChunk126_17_61
  · exact lpChunk126_17_62
  · exact lpChunk126_17_63
def lpNode126_17 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_17 := .leaf lpCombo126_17
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_17 lpCombo126_17 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_17[j]!)
    (by decide +kernel) lpAll126_17 (by decide +kernel))

#print axioms lpNode126_17

end UnionClosedBoundary.FiniteMask
