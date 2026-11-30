import CardinalityTenOrbitCert13Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim13_5 : List ℤ := [-7, -2, 0, 0, -47, -25, -82, -41, 0, 0, 0, 0, 0, 0, 0, 0, -27, -11, 0, 0, -51, -29, -82, -35, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -26, -4, -42, -5, 0, 0, 0, 0, 0, 0, 0, 0, -13, -2, 0, 0, -33, -9, -33, -7, -13, 0, 0, 0, -7, -1, -11, -7]
private theorem lpChunk13_5_0 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 0 = (-7:ℤ) := by decide +kernel
private theorem lpChunk13_5_1 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk13_5_2 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_3 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_4 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 4 = (-47:ℤ) := by decide +kernel
private theorem lpChunk13_5_5 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 5 = (-25:ℤ) := by decide +kernel
private theorem lpChunk13_5_6 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 6 = (-82:ℤ) := by decide +kernel
private theorem lpChunk13_5_7 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 7 = (-41:ℤ) := by decide +kernel
private theorem lpChunk13_5_8 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_9 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_10 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_11 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_12 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_13 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_14 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_15 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_16 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 16 = (-27:ℤ) := by decide +kernel
private theorem lpChunk13_5_17 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 17 = (-11:ℤ) := by decide +kernel
private theorem lpChunk13_5_18 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_19 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_20 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 20 = (-51:ℤ) := by decide +kernel
private theorem lpChunk13_5_21 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 21 = (-29:ℤ) := by decide +kernel
private theorem lpChunk13_5_22 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 22 = (-82:ℤ) := by decide +kernel
private theorem lpChunk13_5_23 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 23 = (-35:ℤ) := by decide +kernel
private theorem lpChunk13_5_24 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_25 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_26 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_27 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_28 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_29 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_30 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_31 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_32 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 32 = (-4:ℤ) := by decide +kernel
private theorem lpChunk13_5_33 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_34 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_35 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_36 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 36 = (-26:ℤ) := by decide +kernel
private theorem lpChunk13_5_37 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 37 = (-4:ℤ) := by decide +kernel
private theorem lpChunk13_5_38 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 38 = (-42:ℤ) := by decide +kernel
private theorem lpChunk13_5_39 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 39 = (-5:ℤ) := by decide +kernel
private theorem lpChunk13_5_40 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_41 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_42 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_43 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_44 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_45 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_46 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_47 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_48 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 48 = (-13:ℤ) := by decide +kernel
private theorem lpChunk13_5_49 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk13_5_50 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_51 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_52 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 52 = (-33:ℤ) := by decide +kernel
private theorem lpChunk13_5_53 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 53 = (-9:ℤ) := by decide +kernel
private theorem lpChunk13_5_54 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 54 = (-33:ℤ) := by decide +kernel
private theorem lpChunk13_5_55 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 55 = (-7:ℤ) := by decide +kernel
private theorem lpChunk13_5_56 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 56 = (-13:ℤ) := by decide +kernel
private theorem lpChunk13_5_57 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_58 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_59 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_5_60 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 60 = (-7:ℤ) := by decide +kernel
private theorem lpChunk13_5_61 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 61 = (-1:ℤ) := by decide +kernel
private theorem lpChunk13_5_62 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 62 = (-11:ℤ) := by decide +kernel
private theorem lpChunk13_5_63 : lpSparseChunkValue tenOrbitShape13 lpCombo13_5 63 = (-7:ℤ) := by decide +kernel
private theorem lpAll13_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape13 lpCombo13_5 j.val = lpChunkClaim13_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk13_5_0
  · exact lpChunk13_5_1
  · exact lpChunk13_5_2
  · exact lpChunk13_5_3
  · exact lpChunk13_5_4
  · exact lpChunk13_5_5
  · exact lpChunk13_5_6
  · exact lpChunk13_5_7
  · exact lpChunk13_5_8
  · exact lpChunk13_5_9
  · exact lpChunk13_5_10
  · exact lpChunk13_5_11
  · exact lpChunk13_5_12
  · exact lpChunk13_5_13
  · exact lpChunk13_5_14
  · exact lpChunk13_5_15
  · exact lpChunk13_5_16
  · exact lpChunk13_5_17
  · exact lpChunk13_5_18
  · exact lpChunk13_5_19
  · exact lpChunk13_5_20
  · exact lpChunk13_5_21
  · exact lpChunk13_5_22
  · exact lpChunk13_5_23
  · exact lpChunk13_5_24
  · exact lpChunk13_5_25
  · exact lpChunk13_5_26
  · exact lpChunk13_5_27
  · exact lpChunk13_5_28
  · exact lpChunk13_5_29
  · exact lpChunk13_5_30
  · exact lpChunk13_5_31
  · exact lpChunk13_5_32
  · exact lpChunk13_5_33
  · exact lpChunk13_5_34
  · exact lpChunk13_5_35
  · exact lpChunk13_5_36
  · exact lpChunk13_5_37
  · exact lpChunk13_5_38
  · exact lpChunk13_5_39
  · exact lpChunk13_5_40
  · exact lpChunk13_5_41
  · exact lpChunk13_5_42
  · exact lpChunk13_5_43
  · exact lpChunk13_5_44
  · exact lpChunk13_5_45
  · exact lpChunk13_5_46
  · exact lpChunk13_5_47
  · exact lpChunk13_5_48
  · exact lpChunk13_5_49
  · exact lpChunk13_5_50
  · exact lpChunk13_5_51
  · exact lpChunk13_5_52
  · exact lpChunk13_5_53
  · exact lpChunk13_5_54
  · exact lpChunk13_5_55
  · exact lpChunk13_5_56
  · exact lpChunk13_5_57
  · exact lpChunk13_5_58
  · exact lpChunk13_5_59
  · exact lpChunk13_5_60
  · exact lpChunk13_5_61
  · exact lpChunk13_5_62
  · exact lpChunk13_5_63
def lpNode13_5 : ShapeUnsat 10 tenOrbitShape13 lpAssume13_5 := .leaf lpCombo13_5
  (lpPass_from_sparse_chunks tenOrbitShape13 (shapeKnown 10 tenOrbitShape13) lpAssume13_5 lpCombo13_5 (fun j => lpChunkClaim13_5[j]!)
    (by decide +kernel) lpAll13_5 (by decide +kernel))

#print axioms lpNode13_5

end UnionClosedBoundary.FiniteMask
