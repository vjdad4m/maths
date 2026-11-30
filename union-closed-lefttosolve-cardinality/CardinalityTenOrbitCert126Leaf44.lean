import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_44 : List ℤ := [0, 0, 0, -12, 0, -2, -2, 0, 0, 0, 0, 0, 0, -7, 0, -9, 0, 0, 0, -2, 0, 0, -5, -11, 0, -1, -1, 0, -1, -4, -4, -12, -1, -5, -6, -17, -5, -8, -8, -16, -2, -8, -9, -9, -9, -25, -11, -40, -2, -8, -8, -11, -10, -5, -25, -40, -5, -8, -7, -17, -8, -35, -33, -77]
private theorem lpChunk126_44_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 3 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_44_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_44_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 6 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_44_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 13 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_44_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 15 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_44_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 19 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_44_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 22 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_44_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 23 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_44_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 25 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_44_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 26 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_44_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_44_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 28 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_44_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 29 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_44_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 30 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_44_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 31 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_44_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_44_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 33 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_44_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 34 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_44_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 35 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_44_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 36 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_44_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 37 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_44_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 38 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_44_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 39 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_44_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 40 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_44_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 41 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_44_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 42 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_44_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 43 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_44_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 44 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_44_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 45 = (-25:ℤ) := by decide +kernel
private theorem lpChunk126_44_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 46 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_44_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 47 = (-40:ℤ) := by decide +kernel
private theorem lpChunk126_44_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 48 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_44_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 49 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_44_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 50 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_44_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 51 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_44_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 52 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_44_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 53 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_44_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 54 = (-25:ℤ) := by decide +kernel
private theorem lpChunk126_44_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 55 = (-40:ℤ) := by decide +kernel
private theorem lpChunk126_44_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 56 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_44_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 57 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_44_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 58 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_44_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 59 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_44_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_44_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 61 = (-35:ℤ) := by decide +kernel
private theorem lpChunk126_44_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 62 = (-33:ℤ) := by decide +kernel
private theorem lpChunk126_44_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 63 = (-77:ℤ) := by decide +kernel
private theorem lpAll126_44 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_44 j.val = lpChunkClaim126_44[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_44_0
  · exact lpChunk126_44_1
  · exact lpChunk126_44_2
  · exact lpChunk126_44_3
  · exact lpChunk126_44_4
  · exact lpChunk126_44_5
  · exact lpChunk126_44_6
  · exact lpChunk126_44_7
  · exact lpChunk126_44_8
  · exact lpChunk126_44_9
  · exact lpChunk126_44_10
  · exact lpChunk126_44_11
  · exact lpChunk126_44_12
  · exact lpChunk126_44_13
  · exact lpChunk126_44_14
  · exact lpChunk126_44_15
  · exact lpChunk126_44_16
  · exact lpChunk126_44_17
  · exact lpChunk126_44_18
  · exact lpChunk126_44_19
  · exact lpChunk126_44_20
  · exact lpChunk126_44_21
  · exact lpChunk126_44_22
  · exact lpChunk126_44_23
  · exact lpChunk126_44_24
  · exact lpChunk126_44_25
  · exact lpChunk126_44_26
  · exact lpChunk126_44_27
  · exact lpChunk126_44_28
  · exact lpChunk126_44_29
  · exact lpChunk126_44_30
  · exact lpChunk126_44_31
  · exact lpChunk126_44_32
  · exact lpChunk126_44_33
  · exact lpChunk126_44_34
  · exact lpChunk126_44_35
  · exact lpChunk126_44_36
  · exact lpChunk126_44_37
  · exact lpChunk126_44_38
  · exact lpChunk126_44_39
  · exact lpChunk126_44_40
  · exact lpChunk126_44_41
  · exact lpChunk126_44_42
  · exact lpChunk126_44_43
  · exact lpChunk126_44_44
  · exact lpChunk126_44_45
  · exact lpChunk126_44_46
  · exact lpChunk126_44_47
  · exact lpChunk126_44_48
  · exact lpChunk126_44_49
  · exact lpChunk126_44_50
  · exact lpChunk126_44_51
  · exact lpChunk126_44_52
  · exact lpChunk126_44_53
  · exact lpChunk126_44_54
  · exact lpChunk126_44_55
  · exact lpChunk126_44_56
  · exact lpChunk126_44_57
  · exact lpChunk126_44_58
  · exact lpChunk126_44_59
  · exact lpChunk126_44_60
  · exact lpChunk126_44_61
  · exact lpChunk126_44_62
  · exact lpChunk126_44_63
def lpNode126_44 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_44 := .leaf lpCombo126_44
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_44 lpCombo126_44 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_44[j]!)
    (by decide +kernel) lpAll126_44 (by decide +kernel))

#print axioms lpNode126_44

end UnionClosedBoundary.FiniteMask
