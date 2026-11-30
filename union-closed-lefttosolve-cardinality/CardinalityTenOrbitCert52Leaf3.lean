import CardinalityTenOrbitCert52Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim52_3 : List ℤ := [-2, -50, 0, 0, -2, -39, 0, 0, -2, -43, 0, 0, 0, -5, 0, 0, -3, -37, 0, 0, 0, -5, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, -2, -41, 0, 0, 0, -5, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk52_3_0 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk52_3_1 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 1 = (-50:ℤ) := by decide +kernel
private theorem lpChunk52_3_2 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_3 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_4 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk52_3_5 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 5 = (-39:ℤ) := by decide +kernel
private theorem lpChunk52_3_6 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_7 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_8 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk52_3_9 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 9 = (-43:ℤ) := by decide +kernel
private theorem lpChunk52_3_10 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_11 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_12 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_13 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 13 = (-5:ℤ) := by decide +kernel
private theorem lpChunk52_3_14 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_15 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_16 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 16 = (-3:ℤ) := by decide +kernel
private theorem lpChunk52_3_17 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 17 = (-37:ℤ) := by decide +kernel
private theorem lpChunk52_3_18 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_19 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_20 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_21 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 21 = (-5:ℤ) := by decide +kernel
private theorem lpChunk52_3_22 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_23 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_24 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_25 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 25 = (-5:ℤ) := by decide +kernel
private theorem lpChunk52_3_26 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_27 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_28 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_29 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_30 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_31 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_32 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 32 = (-2:ℤ) := by decide +kernel
private theorem lpChunk52_3_33 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 33 = (-41:ℤ) := by decide +kernel
private theorem lpChunk52_3_34 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_35 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_36 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_37 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 37 = (-5:ℤ) := by decide +kernel
private theorem lpChunk52_3_38 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_39 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_40 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_41 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 41 = (-5:ℤ) := by decide +kernel
private theorem lpChunk52_3_42 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_43 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_44 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_45 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_46 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_47 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_48 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_49 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 49 = (-5:ℤ) := by decide +kernel
private theorem lpChunk52_3_50 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_51 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_52 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_53 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_54 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_55 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_56 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_57 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_58 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_59 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_60 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_61 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_62 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_3_63 : lpSparseChunkValue tenOrbitShape52 lpCombo52_3 63 = (0:ℤ) := by decide +kernel
private theorem lpAll52_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape52 lpCombo52_3 j.val = lpChunkClaim52_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk52_3_0
  · exact lpChunk52_3_1
  · exact lpChunk52_3_2
  · exact lpChunk52_3_3
  · exact lpChunk52_3_4
  · exact lpChunk52_3_5
  · exact lpChunk52_3_6
  · exact lpChunk52_3_7
  · exact lpChunk52_3_8
  · exact lpChunk52_3_9
  · exact lpChunk52_3_10
  · exact lpChunk52_3_11
  · exact lpChunk52_3_12
  · exact lpChunk52_3_13
  · exact lpChunk52_3_14
  · exact lpChunk52_3_15
  · exact lpChunk52_3_16
  · exact lpChunk52_3_17
  · exact lpChunk52_3_18
  · exact lpChunk52_3_19
  · exact lpChunk52_3_20
  · exact lpChunk52_3_21
  · exact lpChunk52_3_22
  · exact lpChunk52_3_23
  · exact lpChunk52_3_24
  · exact lpChunk52_3_25
  · exact lpChunk52_3_26
  · exact lpChunk52_3_27
  · exact lpChunk52_3_28
  · exact lpChunk52_3_29
  · exact lpChunk52_3_30
  · exact lpChunk52_3_31
  · exact lpChunk52_3_32
  · exact lpChunk52_3_33
  · exact lpChunk52_3_34
  · exact lpChunk52_3_35
  · exact lpChunk52_3_36
  · exact lpChunk52_3_37
  · exact lpChunk52_3_38
  · exact lpChunk52_3_39
  · exact lpChunk52_3_40
  · exact lpChunk52_3_41
  · exact lpChunk52_3_42
  · exact lpChunk52_3_43
  · exact lpChunk52_3_44
  · exact lpChunk52_3_45
  · exact lpChunk52_3_46
  · exact lpChunk52_3_47
  · exact lpChunk52_3_48
  · exact lpChunk52_3_49
  · exact lpChunk52_3_50
  · exact lpChunk52_3_51
  · exact lpChunk52_3_52
  · exact lpChunk52_3_53
  · exact lpChunk52_3_54
  · exact lpChunk52_3_55
  · exact lpChunk52_3_56
  · exact lpChunk52_3_57
  · exact lpChunk52_3_58
  · exact lpChunk52_3_59
  · exact lpChunk52_3_60
  · exact lpChunk52_3_61
  · exact lpChunk52_3_62
  · exact lpChunk52_3_63
def lpNode52_3 : ShapeUnsat 10 tenOrbitShape52 lpAssume52_3 := .leaf lpCombo52_3
  (lpPass_from_sparse_chunks tenOrbitShape52 (shapeKnown 10 tenOrbitShape52) lpAssume52_3 lpCombo52_3 (fun j => lpChunkClaim52_3[j]!)
    (by decide +kernel) lpAll52_3 (by decide +kernel))

#print axioms lpNode52_3

end UnionClosedBoundary.FiniteMask
