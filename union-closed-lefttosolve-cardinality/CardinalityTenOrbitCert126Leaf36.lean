import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_36 : List ℤ := [-1, 0, -2, -1, -13, -13, -11, -18, -13, -19, -12, -17, -43, -29, -37, -33, 0, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0, -24, -16, -16, -13, 0, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0, -25, -16, -20, -14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0]
private theorem lpChunk126_36_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_36_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_36_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 3 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_36_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 4 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_36_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 5 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_36_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 6 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_36_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 7 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_36_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 8 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_36_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 9 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_36_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 10 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_36_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 11 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_36_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 12 = (-43:ℤ) := by decide +kernel
private theorem lpChunk126_36_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 13 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_36_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 14 = (-37:ℤ) := by decide +kernel
private theorem lpChunk126_36_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 15 = (-33:ℤ) := by decide +kernel
private theorem lpChunk126_36_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 20 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_36_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_36_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 28 = (-24:ℤ) := by decide +kernel
private theorem lpChunk126_36_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 29 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_36_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 30 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_36_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 31 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_36_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 36 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_36_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_36_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 44 = (-25:ℤ) := by decide +kernel
private theorem lpChunk126_36_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 45 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_36_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 46 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_36_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 47 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_36_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 60 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_36_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_36_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_36 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_36 j.val = lpChunkClaim126_36[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_36_0
  · exact lpChunk126_36_1
  · exact lpChunk126_36_2
  · exact lpChunk126_36_3
  · exact lpChunk126_36_4
  · exact lpChunk126_36_5
  · exact lpChunk126_36_6
  · exact lpChunk126_36_7
  · exact lpChunk126_36_8
  · exact lpChunk126_36_9
  · exact lpChunk126_36_10
  · exact lpChunk126_36_11
  · exact lpChunk126_36_12
  · exact lpChunk126_36_13
  · exact lpChunk126_36_14
  · exact lpChunk126_36_15
  · exact lpChunk126_36_16
  · exact lpChunk126_36_17
  · exact lpChunk126_36_18
  · exact lpChunk126_36_19
  · exact lpChunk126_36_20
  · exact lpChunk126_36_21
  · exact lpChunk126_36_22
  · exact lpChunk126_36_23
  · exact lpChunk126_36_24
  · exact lpChunk126_36_25
  · exact lpChunk126_36_26
  · exact lpChunk126_36_27
  · exact lpChunk126_36_28
  · exact lpChunk126_36_29
  · exact lpChunk126_36_30
  · exact lpChunk126_36_31
  · exact lpChunk126_36_32
  · exact lpChunk126_36_33
  · exact lpChunk126_36_34
  · exact lpChunk126_36_35
  · exact lpChunk126_36_36
  · exact lpChunk126_36_37
  · exact lpChunk126_36_38
  · exact lpChunk126_36_39
  · exact lpChunk126_36_40
  · exact lpChunk126_36_41
  · exact lpChunk126_36_42
  · exact lpChunk126_36_43
  · exact lpChunk126_36_44
  · exact lpChunk126_36_45
  · exact lpChunk126_36_46
  · exact lpChunk126_36_47
  · exact lpChunk126_36_48
  · exact lpChunk126_36_49
  · exact lpChunk126_36_50
  · exact lpChunk126_36_51
  · exact lpChunk126_36_52
  · exact lpChunk126_36_53
  · exact lpChunk126_36_54
  · exact lpChunk126_36_55
  · exact lpChunk126_36_56
  · exact lpChunk126_36_57
  · exact lpChunk126_36_58
  · exact lpChunk126_36_59
  · exact lpChunk126_36_60
  · exact lpChunk126_36_61
  · exact lpChunk126_36_62
  · exact lpChunk126_36_63
def lpNode126_36 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_36 := .leaf lpCombo126_36
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_36 lpCombo126_36 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_36[j]!)
    (by decide +kernel) lpAll126_36 (by decide +kernel))

#print axioms lpNode126_36

end UnionClosedBoundary.FiniteMask
