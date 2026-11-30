import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitCert8Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim8_13 : List ℤ := [-8, -20, 0, -2, 0, 0, 0, 0, -36, -51, -12, -24, 0, 0, 0, 0, -21, -47, -2, -19, 0, 0, 0, 0, -39, -61, -23, -43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -11, 0, -2, 0, 0, 0, 0, 0, -8, 0, -1, 0, 0, 0, 0, -11, -30, -1, -6, -4, -13, -1, -12]
private theorem lpChunk8_13_0 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 0 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_13_1 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 1 = (-20:ℤ) := by decide +kernel
private theorem lpChunk8_13_2 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_3 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 3 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_13_4 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_5 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_6 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_7 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_8 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 8 = (-36:ℤ) := by decide +kernel
private theorem lpChunk8_13_9 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 9 = (-51:ℤ) := by decide +kernel
private theorem lpChunk8_13_10 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 10 = (-12:ℤ) := by decide +kernel
private theorem lpChunk8_13_11 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 11 = (-24:ℤ) := by decide +kernel
private theorem lpChunk8_13_12 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_13 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_14 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_15 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_16 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 16 = (-21:ℤ) := by decide +kernel
private theorem lpChunk8_13_17 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 17 = (-47:ℤ) := by decide +kernel
private theorem lpChunk8_13_18 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 18 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_13_19 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 19 = (-19:ℤ) := by decide +kernel
private theorem lpChunk8_13_20 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_21 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_22 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_23 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_24 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 24 = (-39:ℤ) := by decide +kernel
private theorem lpChunk8_13_25 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 25 = (-61:ℤ) := by decide +kernel
private theorem lpChunk8_13_26 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 26 = (-23:ℤ) := by decide +kernel
private theorem lpChunk8_13_27 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 27 = (-43:ℤ) := by decide +kernel
private theorem lpChunk8_13_28 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_29 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_30 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_31 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_32 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_33 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_34 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_35 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_36 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_37 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_38 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_39 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_40 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk8_13_41 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 41 = (-11:ℤ) := by decide +kernel
private theorem lpChunk8_13_42 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_43 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 43 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_13_44 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_45 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_46 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_47 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_48 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_49 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 49 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_13_50 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_51 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_13_52 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_53 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_54 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_55 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_13_56 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 56 = (-11:ℤ) := by decide +kernel
private theorem lpChunk8_13_57 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 57 = (-30:ℤ) := by decide +kernel
private theorem lpChunk8_13_58 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_13_59 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 59 = (-6:ℤ) := by decide +kernel
private theorem lpChunk8_13_60 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 60 = (-4:ℤ) := by decide +kernel
private theorem lpChunk8_13_61 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 61 = (-13:ℤ) := by decide +kernel
private theorem lpChunk8_13_62 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 62 = (-1:ℤ) := by decide +kernel
private theorem lpChunk8_13_63 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 63 = (-12:ℤ) := by decide +kernel
private theorem lpAll8_13 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_13 j.val = lpChunkClaim8_13[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk8_13_0
  · exact lpChunk8_13_1
  · exact lpChunk8_13_2
  · exact lpChunk8_13_3
  · exact lpChunk8_13_4
  · exact lpChunk8_13_5
  · exact lpChunk8_13_6
  · exact lpChunk8_13_7
  · exact lpChunk8_13_8
  · exact lpChunk8_13_9
  · exact lpChunk8_13_10
  · exact lpChunk8_13_11
  · exact lpChunk8_13_12
  · exact lpChunk8_13_13
  · exact lpChunk8_13_14
  · exact lpChunk8_13_15
  · exact lpChunk8_13_16
  · exact lpChunk8_13_17
  · exact lpChunk8_13_18
  · exact lpChunk8_13_19
  · exact lpChunk8_13_20
  · exact lpChunk8_13_21
  · exact lpChunk8_13_22
  · exact lpChunk8_13_23
  · exact lpChunk8_13_24
  · exact lpChunk8_13_25
  · exact lpChunk8_13_26
  · exact lpChunk8_13_27
  · exact lpChunk8_13_28
  · exact lpChunk8_13_29
  · exact lpChunk8_13_30
  · exact lpChunk8_13_31
  · exact lpChunk8_13_32
  · exact lpChunk8_13_33
  · exact lpChunk8_13_34
  · exact lpChunk8_13_35
  · exact lpChunk8_13_36
  · exact lpChunk8_13_37
  · exact lpChunk8_13_38
  · exact lpChunk8_13_39
  · exact lpChunk8_13_40
  · exact lpChunk8_13_41
  · exact lpChunk8_13_42
  · exact lpChunk8_13_43
  · exact lpChunk8_13_44
  · exact lpChunk8_13_45
  · exact lpChunk8_13_46
  · exact lpChunk8_13_47
  · exact lpChunk8_13_48
  · exact lpChunk8_13_49
  · exact lpChunk8_13_50
  · exact lpChunk8_13_51
  · exact lpChunk8_13_52
  · exact lpChunk8_13_53
  · exact lpChunk8_13_54
  · exact lpChunk8_13_55
  · exact lpChunk8_13_56
  · exact lpChunk8_13_57
  · exact lpChunk8_13_58
  · exact lpChunk8_13_59
  · exact lpChunk8_13_60
  · exact lpChunk8_13_61
  · exact lpChunk8_13_62
  · exact lpChunk8_13_63
def lpNode8_13 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_13 := .leaf lpCombo8_13
  (lpPass_from_cached_chunks tenOrbitShape8 (shapeKnown 10 tenOrbitShape8) lpAssume8_13 lpCombo8_13 tenOrbitSlotMask8 tenOrbitSlotMask8_checked (fun j => lpChunkClaim8_13[j]!)
    (by decide +kernel) lpAll8_13 (by decide +kernel))

#print axioms lpNode8_13

end UnionClosedBoundary.FiniteMask
