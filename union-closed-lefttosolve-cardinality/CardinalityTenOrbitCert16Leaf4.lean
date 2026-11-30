import CardinalityTenOrbitCert16Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim16_4 : List ℤ := [-4, -3, 0, 0, -29, -21, 0, 0, -20, -13, 0, 0, -34, -22, -48, -27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, -1, 0, 0, -11, -2, 0, 0, -10, -1, 0, 0, -8, -3, -8, -3]
private theorem lpChunk16_4_0 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk16_4_1 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 1 = (-3:ℤ) := by decide +kernel
private theorem lpChunk16_4_2 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_3 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_4 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 4 = (-29:ℤ) := by decide +kernel
private theorem lpChunk16_4_5 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 5 = (-21:ℤ) := by decide +kernel
private theorem lpChunk16_4_6 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_7 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_8 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 8 = (-20:ℤ) := by decide +kernel
private theorem lpChunk16_4_9 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 9 = (-13:ℤ) := by decide +kernel
private theorem lpChunk16_4_10 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_11 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_12 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 12 = (-34:ℤ) := by decide +kernel
private theorem lpChunk16_4_13 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 13 = (-22:ℤ) := by decide +kernel
private theorem lpChunk16_4_14 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 14 = (-48:ℤ) := by decide +kernel
private theorem lpChunk16_4_15 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 15 = (-27:ℤ) := by decide +kernel
private theorem lpChunk16_4_16 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_17 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_18 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_19 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_20 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_21 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_22 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_23 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_24 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_25 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_26 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_27 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_28 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_29 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_30 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_31 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_32 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_33 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_34 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_35 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_36 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_37 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_38 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_39 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_40 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_41 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_42 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_43 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_44 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_45 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_46 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_47 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_48 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 48 = (-6:ℤ) := by decide +kernel
private theorem lpChunk16_4_49 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 49 = (-1:ℤ) := by decide +kernel
private theorem lpChunk16_4_50 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_51 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_52 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 52 = (-11:ℤ) := by decide +kernel
private theorem lpChunk16_4_53 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk16_4_54 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_55 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_56 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 56 = (-10:ℤ) := by decide +kernel
private theorem lpChunk16_4_57 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 57 = (-1:ℤ) := by decide +kernel
private theorem lpChunk16_4_58 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_59 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_4_60 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk16_4_61 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 61 = (-3:ℤ) := by decide +kernel
private theorem lpChunk16_4_62 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 62 = (-8:ℤ) := by decide +kernel
private theorem lpChunk16_4_63 : lpSparseChunkValue tenOrbitShape16 lpCombo16_4 63 = (-3:ℤ) := by decide +kernel
private theorem lpAll16_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape16 lpCombo16_4 j.val = lpChunkClaim16_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk16_4_0
  · exact lpChunk16_4_1
  · exact lpChunk16_4_2
  · exact lpChunk16_4_3
  · exact lpChunk16_4_4
  · exact lpChunk16_4_5
  · exact lpChunk16_4_6
  · exact lpChunk16_4_7
  · exact lpChunk16_4_8
  · exact lpChunk16_4_9
  · exact lpChunk16_4_10
  · exact lpChunk16_4_11
  · exact lpChunk16_4_12
  · exact lpChunk16_4_13
  · exact lpChunk16_4_14
  · exact lpChunk16_4_15
  · exact lpChunk16_4_16
  · exact lpChunk16_4_17
  · exact lpChunk16_4_18
  · exact lpChunk16_4_19
  · exact lpChunk16_4_20
  · exact lpChunk16_4_21
  · exact lpChunk16_4_22
  · exact lpChunk16_4_23
  · exact lpChunk16_4_24
  · exact lpChunk16_4_25
  · exact lpChunk16_4_26
  · exact lpChunk16_4_27
  · exact lpChunk16_4_28
  · exact lpChunk16_4_29
  · exact lpChunk16_4_30
  · exact lpChunk16_4_31
  · exact lpChunk16_4_32
  · exact lpChunk16_4_33
  · exact lpChunk16_4_34
  · exact lpChunk16_4_35
  · exact lpChunk16_4_36
  · exact lpChunk16_4_37
  · exact lpChunk16_4_38
  · exact lpChunk16_4_39
  · exact lpChunk16_4_40
  · exact lpChunk16_4_41
  · exact lpChunk16_4_42
  · exact lpChunk16_4_43
  · exact lpChunk16_4_44
  · exact lpChunk16_4_45
  · exact lpChunk16_4_46
  · exact lpChunk16_4_47
  · exact lpChunk16_4_48
  · exact lpChunk16_4_49
  · exact lpChunk16_4_50
  · exact lpChunk16_4_51
  · exact lpChunk16_4_52
  · exact lpChunk16_4_53
  · exact lpChunk16_4_54
  · exact lpChunk16_4_55
  · exact lpChunk16_4_56
  · exact lpChunk16_4_57
  · exact lpChunk16_4_58
  · exact lpChunk16_4_59
  · exact lpChunk16_4_60
  · exact lpChunk16_4_61
  · exact lpChunk16_4_62
  · exact lpChunk16_4_63
def lpNode16_4 : ShapeUnsat 10 tenOrbitShape16 lpAssume16_4 := .leaf lpCombo16_4
  (lpPass_from_sparse_chunks tenOrbitShape16 (shapeKnown 10 tenOrbitShape16) lpAssume16_4 lpCombo16_4 (fun j => lpChunkClaim16_4[j]!)
    (by decide +kernel) lpAll16_4 (by decide +kernel))

#print axioms lpNode16_4

end UnionClosedBoundary.FiniteMask
