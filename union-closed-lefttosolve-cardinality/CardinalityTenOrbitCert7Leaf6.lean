import CardinalityTenOrbitCert7Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim7_6 : List ℤ := [-6, -8, -8, -13, 0, 0, 0, 0, -5, -13, -13, -18, -12, -7, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -22, -17, -15, -21, 0, 0, 0, 0, -22, -28, -26, -32, 0, -16, -16, -62]
private theorem lpChunk7_6_0 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk7_6_1 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 1 = (-8:ℤ) := by decide +kernel
private theorem lpChunk7_6_2 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk7_6_3 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 3 = (-13:ℤ) := by decide +kernel
private theorem lpChunk7_6_4 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_5 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_6 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_7 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_8 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 8 = (-5:ℤ) := by decide +kernel
private theorem lpChunk7_6_9 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 9 = (-13:ℤ) := by decide +kernel
private theorem lpChunk7_6_10 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 10 = (-13:ℤ) := by decide +kernel
private theorem lpChunk7_6_11 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 11 = (-18:ℤ) := by decide +kernel
private theorem lpChunk7_6_12 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 12 = (-12:ℤ) := by decide +kernel
private theorem lpChunk7_6_13 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 13 = (-7:ℤ) := by decide +kernel
private theorem lpChunk7_6_14 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 14 = (-7:ℤ) := by decide +kernel
private theorem lpChunk7_6_15 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_16 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_17 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_18 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_19 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_20 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_21 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_22 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_23 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_24 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_25 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_26 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_27 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_28 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_29 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_30 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_31 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_32 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_33 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_34 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_35 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_36 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_37 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_38 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_39 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_40 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_41 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_42 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_43 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_44 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_45 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_46 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_47 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_48 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 48 = (-22:ℤ) := by decide +kernel
private theorem lpChunk7_6_49 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 49 = (-17:ℤ) := by decide +kernel
private theorem lpChunk7_6_50 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 50 = (-15:ℤ) := by decide +kernel
private theorem lpChunk7_6_51 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 51 = (-21:ℤ) := by decide +kernel
private theorem lpChunk7_6_52 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_53 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_54 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_55 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_56 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 56 = (-22:ℤ) := by decide +kernel
private theorem lpChunk7_6_57 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 57 = (-28:ℤ) := by decide +kernel
private theorem lpChunk7_6_58 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 58 = (-26:ℤ) := by decide +kernel
private theorem lpChunk7_6_59 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 59 = (-32:ℤ) := by decide +kernel
private theorem lpChunk7_6_60 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_6_61 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 61 = (-16:ℤ) := by decide +kernel
private theorem lpChunk7_6_62 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 62 = (-16:ℤ) := by decide +kernel
private theorem lpChunk7_6_63 : lpSparseChunkValue tenOrbitShape7 lpCombo7_6 63 = (-62:ℤ) := by decide +kernel
private theorem lpAll7_6 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape7 lpCombo7_6 j.val = lpChunkClaim7_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk7_6_0
  · exact lpChunk7_6_1
  · exact lpChunk7_6_2
  · exact lpChunk7_6_3
  · exact lpChunk7_6_4
  · exact lpChunk7_6_5
  · exact lpChunk7_6_6
  · exact lpChunk7_6_7
  · exact lpChunk7_6_8
  · exact lpChunk7_6_9
  · exact lpChunk7_6_10
  · exact lpChunk7_6_11
  · exact lpChunk7_6_12
  · exact lpChunk7_6_13
  · exact lpChunk7_6_14
  · exact lpChunk7_6_15
  · exact lpChunk7_6_16
  · exact lpChunk7_6_17
  · exact lpChunk7_6_18
  · exact lpChunk7_6_19
  · exact lpChunk7_6_20
  · exact lpChunk7_6_21
  · exact lpChunk7_6_22
  · exact lpChunk7_6_23
  · exact lpChunk7_6_24
  · exact lpChunk7_6_25
  · exact lpChunk7_6_26
  · exact lpChunk7_6_27
  · exact lpChunk7_6_28
  · exact lpChunk7_6_29
  · exact lpChunk7_6_30
  · exact lpChunk7_6_31
  · exact lpChunk7_6_32
  · exact lpChunk7_6_33
  · exact lpChunk7_6_34
  · exact lpChunk7_6_35
  · exact lpChunk7_6_36
  · exact lpChunk7_6_37
  · exact lpChunk7_6_38
  · exact lpChunk7_6_39
  · exact lpChunk7_6_40
  · exact lpChunk7_6_41
  · exact lpChunk7_6_42
  · exact lpChunk7_6_43
  · exact lpChunk7_6_44
  · exact lpChunk7_6_45
  · exact lpChunk7_6_46
  · exact lpChunk7_6_47
  · exact lpChunk7_6_48
  · exact lpChunk7_6_49
  · exact lpChunk7_6_50
  · exact lpChunk7_6_51
  · exact lpChunk7_6_52
  · exact lpChunk7_6_53
  · exact lpChunk7_6_54
  · exact lpChunk7_6_55
  · exact lpChunk7_6_56
  · exact lpChunk7_6_57
  · exact lpChunk7_6_58
  · exact lpChunk7_6_59
  · exact lpChunk7_6_60
  · exact lpChunk7_6_61
  · exact lpChunk7_6_62
  · exact lpChunk7_6_63
def lpNode7_6 : ShapeUnsat 10 tenOrbitShape7 lpAssume7_6 := .leaf lpCombo7_6
  (lpPass_from_sparse_chunks tenOrbitShape7 (shapeKnown 10 tenOrbitShape7) lpAssume7_6 lpCombo7_6 (fun j => lpChunkClaim7_6[j]!)
    (by decide +kernel) lpAll7_6 (by decide +kernel))

#print axioms lpNode7_6

end UnionClosedBoundary.FiniteMask
