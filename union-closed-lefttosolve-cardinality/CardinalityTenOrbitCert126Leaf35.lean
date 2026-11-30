import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_35 : List ℤ := [-2, -18, -2, -13, -16, -47, -14, -43, -1, -7, 0, -6, -8, -41, 0, -29, -2, -7, 0, -7, -8, -40, 0, -28, 0, 0, 0, 0, -2, -21, 0, 0, -1, -7, 0, -6, -8, -42, 0, -28, 0, 0, 0, 0, -2, -24, 0, 0, 0, 0, 0, 0, -2, -31, 0, 0, 0, 0, 0, 0, 0, -13, 0, -23]
private theorem lpChunk126_35_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_35_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 1 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_35_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_35_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 3 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_35_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 4 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_35_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 5 = (-47:ℤ) := by decide +kernel
private theorem lpChunk126_35_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 6 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_35_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 7 = (-43:ℤ) := by decide +kernel
private theorem lpChunk126_35_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_35_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 9 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_35_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 11 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_35_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 12 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_35_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 13 = (-41:ℤ) := by decide +kernel
private theorem lpChunk126_35_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 15 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_35_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 16 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_35_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 17 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_35_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 19 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_35_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 20 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_35_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 21 = (-40:ℤ) := by decide +kernel
private theorem lpChunk126_35_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 23 = (-28:ℤ) := by decide +kernel
private theorem lpChunk126_35_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 28 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_35_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 29 = (-21:ℤ) := by decide +kernel
private theorem lpChunk126_35_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_35_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 33 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_35_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 35 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_35_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 36 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_35_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 37 = (-42:ℤ) := by decide +kernel
private theorem lpChunk126_35_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 39 = (-28:ℤ) := by decide +kernel
private theorem lpChunk126_35_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_35_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 45 = (-24:ℤ) := by decide +kernel
private theorem lpChunk126_35_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_35_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 53 = (-31:ℤ) := by decide +kernel
private theorem lpChunk126_35_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 61 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_35_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_35_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 63 = (-23:ℤ) := by decide +kernel
private theorem lpAll126_35 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_35 j.val = lpChunkClaim126_35[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_35_0
  · exact lpChunk126_35_1
  · exact lpChunk126_35_2
  · exact lpChunk126_35_3
  · exact lpChunk126_35_4
  · exact lpChunk126_35_5
  · exact lpChunk126_35_6
  · exact lpChunk126_35_7
  · exact lpChunk126_35_8
  · exact lpChunk126_35_9
  · exact lpChunk126_35_10
  · exact lpChunk126_35_11
  · exact lpChunk126_35_12
  · exact lpChunk126_35_13
  · exact lpChunk126_35_14
  · exact lpChunk126_35_15
  · exact lpChunk126_35_16
  · exact lpChunk126_35_17
  · exact lpChunk126_35_18
  · exact lpChunk126_35_19
  · exact lpChunk126_35_20
  · exact lpChunk126_35_21
  · exact lpChunk126_35_22
  · exact lpChunk126_35_23
  · exact lpChunk126_35_24
  · exact lpChunk126_35_25
  · exact lpChunk126_35_26
  · exact lpChunk126_35_27
  · exact lpChunk126_35_28
  · exact lpChunk126_35_29
  · exact lpChunk126_35_30
  · exact lpChunk126_35_31
  · exact lpChunk126_35_32
  · exact lpChunk126_35_33
  · exact lpChunk126_35_34
  · exact lpChunk126_35_35
  · exact lpChunk126_35_36
  · exact lpChunk126_35_37
  · exact lpChunk126_35_38
  · exact lpChunk126_35_39
  · exact lpChunk126_35_40
  · exact lpChunk126_35_41
  · exact lpChunk126_35_42
  · exact lpChunk126_35_43
  · exact lpChunk126_35_44
  · exact lpChunk126_35_45
  · exact lpChunk126_35_46
  · exact lpChunk126_35_47
  · exact lpChunk126_35_48
  · exact lpChunk126_35_49
  · exact lpChunk126_35_50
  · exact lpChunk126_35_51
  · exact lpChunk126_35_52
  · exact lpChunk126_35_53
  · exact lpChunk126_35_54
  · exact lpChunk126_35_55
  · exact lpChunk126_35_56
  · exact lpChunk126_35_57
  · exact lpChunk126_35_58
  · exact lpChunk126_35_59
  · exact lpChunk126_35_60
  · exact lpChunk126_35_61
  · exact lpChunk126_35_62
  · exact lpChunk126_35_63
def lpNode126_35 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_35 := .leaf lpCombo126_35
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_35 lpCombo126_35 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_35[j]!)
    (by decide +kernel) lpAll126_35 (by decide +kernel))

#print axioms lpNode126_35

end UnionClosedBoundary.FiniteMask
