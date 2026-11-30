import CardinalityTenOrbitCert16Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim16_5 : List ℤ := [-10, -8, 0, 0, -40, -44, 0, 0, -4, -1, 0, 0, -24, -11, -20, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, -23, -7, 0, 0, 0, 0, 0, 0, -2, 0, -1, 0]
private theorem lpChunk16_5_0 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 0 = (-10:ℤ) := by decide +kernel
private theorem lpChunk16_5_1 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 1 = (-8:ℤ) := by decide +kernel
private theorem lpChunk16_5_2 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_3 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_4 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 4 = (-40:ℤ) := by decide +kernel
private theorem lpChunk16_5_5 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 5 = (-44:ℤ) := by decide +kernel
private theorem lpChunk16_5_6 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_7 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_8 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 8 = (-4:ℤ) := by decide +kernel
private theorem lpChunk16_5_9 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 9 = (-1:ℤ) := by decide +kernel
private theorem lpChunk16_5_10 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_11 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_12 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 12 = (-24:ℤ) := by decide +kernel
private theorem lpChunk16_5_13 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 13 = (-11:ℤ) := by decide +kernel
private theorem lpChunk16_5_14 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 14 = (-20:ℤ) := by decide +kernel
private theorem lpChunk16_5_15 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 15 = (-4:ℤ) := by decide +kernel
private theorem lpChunk16_5_16 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_17 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_18 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_19 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_20 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_21 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_22 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_23 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_24 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_25 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_26 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_27 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_28 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_29 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_30 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_31 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_32 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_33 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_34 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_35 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_36 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_37 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_38 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_39 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_40 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_41 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_42 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_43 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_44 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_45 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_46 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_47 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_48 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 48 = (-3:ℤ) := by decide +kernel
private theorem lpChunk16_5_49 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_50 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_51 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_52 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 52 = (-23:ℤ) := by decide +kernel
private theorem lpChunk16_5_53 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 53 = (-7:ℤ) := by decide +kernel
private theorem lpChunk16_5_54 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_55 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_56 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_57 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_58 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_59 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_60 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 60 = (-2:ℤ) := by decide +kernel
private theorem lpChunk16_5_61 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_5_62 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 62 = (-1:ℤ) := by decide +kernel
private theorem lpChunk16_5_63 : lpSparseChunkValue tenOrbitShape16 lpCombo16_5 63 = (0:ℤ) := by decide +kernel
private theorem lpAll16_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape16 lpCombo16_5 j.val = lpChunkClaim16_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk16_5_0
  · exact lpChunk16_5_1
  · exact lpChunk16_5_2
  · exact lpChunk16_5_3
  · exact lpChunk16_5_4
  · exact lpChunk16_5_5
  · exact lpChunk16_5_6
  · exact lpChunk16_5_7
  · exact lpChunk16_5_8
  · exact lpChunk16_5_9
  · exact lpChunk16_5_10
  · exact lpChunk16_5_11
  · exact lpChunk16_5_12
  · exact lpChunk16_5_13
  · exact lpChunk16_5_14
  · exact lpChunk16_5_15
  · exact lpChunk16_5_16
  · exact lpChunk16_5_17
  · exact lpChunk16_5_18
  · exact lpChunk16_5_19
  · exact lpChunk16_5_20
  · exact lpChunk16_5_21
  · exact lpChunk16_5_22
  · exact lpChunk16_5_23
  · exact lpChunk16_5_24
  · exact lpChunk16_5_25
  · exact lpChunk16_5_26
  · exact lpChunk16_5_27
  · exact lpChunk16_5_28
  · exact lpChunk16_5_29
  · exact lpChunk16_5_30
  · exact lpChunk16_5_31
  · exact lpChunk16_5_32
  · exact lpChunk16_5_33
  · exact lpChunk16_5_34
  · exact lpChunk16_5_35
  · exact lpChunk16_5_36
  · exact lpChunk16_5_37
  · exact lpChunk16_5_38
  · exact lpChunk16_5_39
  · exact lpChunk16_5_40
  · exact lpChunk16_5_41
  · exact lpChunk16_5_42
  · exact lpChunk16_5_43
  · exact lpChunk16_5_44
  · exact lpChunk16_5_45
  · exact lpChunk16_5_46
  · exact lpChunk16_5_47
  · exact lpChunk16_5_48
  · exact lpChunk16_5_49
  · exact lpChunk16_5_50
  · exact lpChunk16_5_51
  · exact lpChunk16_5_52
  · exact lpChunk16_5_53
  · exact lpChunk16_5_54
  · exact lpChunk16_5_55
  · exact lpChunk16_5_56
  · exact lpChunk16_5_57
  · exact lpChunk16_5_58
  · exact lpChunk16_5_59
  · exact lpChunk16_5_60
  · exact lpChunk16_5_61
  · exact lpChunk16_5_62
  · exact lpChunk16_5_63
def lpNode16_5 : ShapeUnsat 10 tenOrbitShape16 lpAssume16_5 := .leaf lpCombo16_5
  (lpPass_from_sparse_chunks tenOrbitShape16 (shapeKnown 10 tenOrbitShape16) lpAssume16_5 lpCombo16_5 (fun j => lpChunkClaim16_5[j]!)
    (by decide +kernel) lpAll16_5 (by decide +kernel))

#print axioms lpNode16_5

end UnionClosedBoundary.FiniteMask
