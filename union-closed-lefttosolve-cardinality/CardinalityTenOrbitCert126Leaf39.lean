import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_39 : List ℤ := [-1, -3, -3, -14, -3, -6, -6, -6, -3, -6, -7, -6, -14, -7, -6, -2, -2, -5, -5, -1, -5, -2, -1, -2, -5, -5, -2, -2, -2, -2, -2, -1, -5, -8, -7, -6, -8, -4, -4, -6, -6, -4, -4, -7, -11, -6, -6, -2, -4, -6, -5, -3, -5, -6, -6, -2, -7, -6, -2, -1, -7, -1, -1, 0]
private theorem lpChunk126_39_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_39_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 1 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_39_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_39_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 3 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_39_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 4 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_39_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 5 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 6 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 7 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 8 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_39_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 9 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 10 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_39_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 11 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 12 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_39_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 13 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_39_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 14 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 15 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 16 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 17 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_39_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 18 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_39_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 19 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_39_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 20 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_39_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 21 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 22 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_39_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 23 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 24 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_39_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 25 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_39_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 26 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 28 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 30 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 31 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_39_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 32 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_39_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 33 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_39_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 34 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_39_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 35 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 36 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_39_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 37 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_39_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 38 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_39_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 39 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 40 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 41 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_39_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 42 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_39_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 43 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_39_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 44 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_39_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 45 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 46 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 47 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_39_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 49 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 50 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_39_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_39_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 52 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_39_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 53 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 54 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 55 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 56 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_39_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 57 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_39_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 58 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_39_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 59 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_39_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 60 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_39_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 61 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_39_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 62 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_39_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_39 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_39 j.val = lpChunkClaim126_39[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_39_0
  · exact lpChunk126_39_1
  · exact lpChunk126_39_2
  · exact lpChunk126_39_3
  · exact lpChunk126_39_4
  · exact lpChunk126_39_5
  · exact lpChunk126_39_6
  · exact lpChunk126_39_7
  · exact lpChunk126_39_8
  · exact lpChunk126_39_9
  · exact lpChunk126_39_10
  · exact lpChunk126_39_11
  · exact lpChunk126_39_12
  · exact lpChunk126_39_13
  · exact lpChunk126_39_14
  · exact lpChunk126_39_15
  · exact lpChunk126_39_16
  · exact lpChunk126_39_17
  · exact lpChunk126_39_18
  · exact lpChunk126_39_19
  · exact lpChunk126_39_20
  · exact lpChunk126_39_21
  · exact lpChunk126_39_22
  · exact lpChunk126_39_23
  · exact lpChunk126_39_24
  · exact lpChunk126_39_25
  · exact lpChunk126_39_26
  · exact lpChunk126_39_27
  · exact lpChunk126_39_28
  · exact lpChunk126_39_29
  · exact lpChunk126_39_30
  · exact lpChunk126_39_31
  · exact lpChunk126_39_32
  · exact lpChunk126_39_33
  · exact lpChunk126_39_34
  · exact lpChunk126_39_35
  · exact lpChunk126_39_36
  · exact lpChunk126_39_37
  · exact lpChunk126_39_38
  · exact lpChunk126_39_39
  · exact lpChunk126_39_40
  · exact lpChunk126_39_41
  · exact lpChunk126_39_42
  · exact lpChunk126_39_43
  · exact lpChunk126_39_44
  · exact lpChunk126_39_45
  · exact lpChunk126_39_46
  · exact lpChunk126_39_47
  · exact lpChunk126_39_48
  · exact lpChunk126_39_49
  · exact lpChunk126_39_50
  · exact lpChunk126_39_51
  · exact lpChunk126_39_52
  · exact lpChunk126_39_53
  · exact lpChunk126_39_54
  · exact lpChunk126_39_55
  · exact lpChunk126_39_56
  · exact lpChunk126_39_57
  · exact lpChunk126_39_58
  · exact lpChunk126_39_59
  · exact lpChunk126_39_60
  · exact lpChunk126_39_61
  · exact lpChunk126_39_62
  · exact lpChunk126_39_63
def lpNode126_39 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_39 := .leaf lpCombo126_39
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_39 lpCombo126_39 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_39[j]!)
    (by decide +kernel) lpAll126_39 (by decide +kernel))

#print axioms lpNode126_39

end UnionClosedBoundary.FiniteMask
