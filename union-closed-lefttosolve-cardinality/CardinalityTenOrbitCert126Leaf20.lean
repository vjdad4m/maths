import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_20 : List ℤ := [0, 0, -3, 0, -2, 0, -25, -7, -2, 0, -25, -7, -25, -7, -51, -20, 0, 0, -4, 0, -3, 0, -29, -5, -3, 0, -29, -5, -29, -5, -41, -17, 0, 0, -3, 0, -4, 0, -29, -5, -4, 0, -29, -5, -29, -5, -32, -17, 0, 0, 0, 0, 0, 0, -18, -2, 0, 0, -17, -2, -17, -2, -52, -14]
private theorem lpChunk126_20_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_20_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_20_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 6 = (-25:ℤ) := by decide +kernel
private theorem lpChunk126_20_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 7 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_20_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_20_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 10 = (-25:ℤ) := by decide +kernel
private theorem lpChunk126_20_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 11 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_20_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 12 = (-25:ℤ) := by decide +kernel
private theorem lpChunk126_20_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 13 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_20_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 14 = (-51:ℤ) := by decide +kernel
private theorem lpChunk126_20_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 15 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_20_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 18 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_20_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 20 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_20_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 22 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_20_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 23 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_20_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_20_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 26 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_20_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 27 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_20_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 28 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_20_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 29 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_20_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 30 = (-41:ℤ) := by decide +kernel
private theorem lpChunk126_20_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 31 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_20_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_20_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 36 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_20_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 38 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_20_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 39 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_20_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_20_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 42 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_20_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 43 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_20_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 44 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_20_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 45 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_20_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 46 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_20_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 47 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_20_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 54 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_20_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 55 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_20_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_20_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 58 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_20_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 59 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_20_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 60 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_20_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 61 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_20_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 62 = (-52:ℤ) := by decide +kernel
private theorem lpChunk126_20_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 63 = (-14:ℤ) := by decide +kernel
private theorem lpAll126_20 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_20 j.val = lpChunkClaim126_20[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_20_0
  · exact lpChunk126_20_1
  · exact lpChunk126_20_2
  · exact lpChunk126_20_3
  · exact lpChunk126_20_4
  · exact lpChunk126_20_5
  · exact lpChunk126_20_6
  · exact lpChunk126_20_7
  · exact lpChunk126_20_8
  · exact lpChunk126_20_9
  · exact lpChunk126_20_10
  · exact lpChunk126_20_11
  · exact lpChunk126_20_12
  · exact lpChunk126_20_13
  · exact lpChunk126_20_14
  · exact lpChunk126_20_15
  · exact lpChunk126_20_16
  · exact lpChunk126_20_17
  · exact lpChunk126_20_18
  · exact lpChunk126_20_19
  · exact lpChunk126_20_20
  · exact lpChunk126_20_21
  · exact lpChunk126_20_22
  · exact lpChunk126_20_23
  · exact lpChunk126_20_24
  · exact lpChunk126_20_25
  · exact lpChunk126_20_26
  · exact lpChunk126_20_27
  · exact lpChunk126_20_28
  · exact lpChunk126_20_29
  · exact lpChunk126_20_30
  · exact lpChunk126_20_31
  · exact lpChunk126_20_32
  · exact lpChunk126_20_33
  · exact lpChunk126_20_34
  · exact lpChunk126_20_35
  · exact lpChunk126_20_36
  · exact lpChunk126_20_37
  · exact lpChunk126_20_38
  · exact lpChunk126_20_39
  · exact lpChunk126_20_40
  · exact lpChunk126_20_41
  · exact lpChunk126_20_42
  · exact lpChunk126_20_43
  · exact lpChunk126_20_44
  · exact lpChunk126_20_45
  · exact lpChunk126_20_46
  · exact lpChunk126_20_47
  · exact lpChunk126_20_48
  · exact lpChunk126_20_49
  · exact lpChunk126_20_50
  · exact lpChunk126_20_51
  · exact lpChunk126_20_52
  · exact lpChunk126_20_53
  · exact lpChunk126_20_54
  · exact lpChunk126_20_55
  · exact lpChunk126_20_56
  · exact lpChunk126_20_57
  · exact lpChunk126_20_58
  · exact lpChunk126_20_59
  · exact lpChunk126_20_60
  · exact lpChunk126_20_61
  · exact lpChunk126_20_62
  · exact lpChunk126_20_63
def lpNode126_20 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_20 := .leaf lpCombo126_20
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_20 lpCombo126_20 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_20[j]!)
    (by decide +kernel) lpAll126_20 (by decide +kernel))

#print axioms lpNode126_20

end UnionClosedBoundary.FiniteMask
