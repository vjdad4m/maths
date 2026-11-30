import CardinalityTenOrbitCert13Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim13_4 : List ℤ := [-26, -46, 0, 0, -9, -3, -16, -8, 0, 0, 0, 0, 0, 0, 0, 0, -17, -12, 0, 0, -1, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -67, -72, 0, 0, -9, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, -26, -24, 0, 0, 0, 0, -3, 0, -16, -9, 0, 0, 0, 0, -1, -1]
private theorem lpChunk13_4_0 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 0 = (-26:ℤ) := by decide +kernel
private theorem lpChunk13_4_1 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 1 = (-46:ℤ) := by decide +kernel
private theorem lpChunk13_4_2 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_3 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_4 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk13_4_5 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 5 = (-3:ℤ) := by decide +kernel
private theorem lpChunk13_4_6 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 6 = (-16:ℤ) := by decide +kernel
private theorem lpChunk13_4_7 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 7 = (-8:ℤ) := by decide +kernel
private theorem lpChunk13_4_8 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_9 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_10 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_11 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_12 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_13 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_14 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_15 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_16 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 16 = (-17:ℤ) := by decide +kernel
private theorem lpChunk13_4_17 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 17 = (-12:ℤ) := by decide +kernel
private theorem lpChunk13_4_18 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_19 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_20 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk13_4_21 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_22 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 22 = (-2:ℤ) := by decide +kernel
private theorem lpChunk13_4_23 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_24 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_25 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_26 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_27 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_28 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_29 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_30 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_31 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_32 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 32 = (-67:ℤ) := by decide +kernel
private theorem lpChunk13_4_33 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 33 = (-72:ℤ) := by decide +kernel
private theorem lpChunk13_4_34 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_35 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_36 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 36 = (-9:ℤ) := by decide +kernel
private theorem lpChunk13_4_37 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_38 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_39 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 39 = (-3:ℤ) := by decide +kernel
private theorem lpChunk13_4_40 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_41 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_42 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_43 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_44 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_45 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_46 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_47 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_48 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 48 = (-26:ℤ) := by decide +kernel
private theorem lpChunk13_4_49 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 49 = (-24:ℤ) := by decide +kernel
private theorem lpChunk13_4_50 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_51 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_52 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_53 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_54 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 54 = (-3:ℤ) := by decide +kernel
private theorem lpChunk13_4_55 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_56 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 56 = (-16:ℤ) := by decide +kernel
private theorem lpChunk13_4_57 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 57 = (-9:ℤ) := by decide +kernel
private theorem lpChunk13_4_58 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_59 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_60 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_61 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_4_62 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 62 = (-1:ℤ) := by decide +kernel
private theorem lpChunk13_4_63 : lpSparseChunkValue tenOrbitShape13 lpCombo13_4 63 = (-1:ℤ) := by decide +kernel
private theorem lpAll13_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape13 lpCombo13_4 j.val = lpChunkClaim13_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk13_4_0
  · exact lpChunk13_4_1
  · exact lpChunk13_4_2
  · exact lpChunk13_4_3
  · exact lpChunk13_4_4
  · exact lpChunk13_4_5
  · exact lpChunk13_4_6
  · exact lpChunk13_4_7
  · exact lpChunk13_4_8
  · exact lpChunk13_4_9
  · exact lpChunk13_4_10
  · exact lpChunk13_4_11
  · exact lpChunk13_4_12
  · exact lpChunk13_4_13
  · exact lpChunk13_4_14
  · exact lpChunk13_4_15
  · exact lpChunk13_4_16
  · exact lpChunk13_4_17
  · exact lpChunk13_4_18
  · exact lpChunk13_4_19
  · exact lpChunk13_4_20
  · exact lpChunk13_4_21
  · exact lpChunk13_4_22
  · exact lpChunk13_4_23
  · exact lpChunk13_4_24
  · exact lpChunk13_4_25
  · exact lpChunk13_4_26
  · exact lpChunk13_4_27
  · exact lpChunk13_4_28
  · exact lpChunk13_4_29
  · exact lpChunk13_4_30
  · exact lpChunk13_4_31
  · exact lpChunk13_4_32
  · exact lpChunk13_4_33
  · exact lpChunk13_4_34
  · exact lpChunk13_4_35
  · exact lpChunk13_4_36
  · exact lpChunk13_4_37
  · exact lpChunk13_4_38
  · exact lpChunk13_4_39
  · exact lpChunk13_4_40
  · exact lpChunk13_4_41
  · exact lpChunk13_4_42
  · exact lpChunk13_4_43
  · exact lpChunk13_4_44
  · exact lpChunk13_4_45
  · exact lpChunk13_4_46
  · exact lpChunk13_4_47
  · exact lpChunk13_4_48
  · exact lpChunk13_4_49
  · exact lpChunk13_4_50
  · exact lpChunk13_4_51
  · exact lpChunk13_4_52
  · exact lpChunk13_4_53
  · exact lpChunk13_4_54
  · exact lpChunk13_4_55
  · exact lpChunk13_4_56
  · exact lpChunk13_4_57
  · exact lpChunk13_4_58
  · exact lpChunk13_4_59
  · exact lpChunk13_4_60
  · exact lpChunk13_4_61
  · exact lpChunk13_4_62
  · exact lpChunk13_4_63
def lpNode13_4 : ShapeUnsat 10 tenOrbitShape13 lpAssume13_4 := .leaf lpCombo13_4
  (lpPass_from_sparse_chunks tenOrbitShape13 (shapeKnown 10 tenOrbitShape13) lpAssume13_4 lpCombo13_4 (fun j => lpChunkClaim13_4[j]!)
    (by decide +kernel) lpAll13_4 (by decide +kernel))

#print axioms lpNode13_4

end UnionClosedBoundary.FiniteMask
