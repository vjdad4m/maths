import CardinalityTenOrbitCert118Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim118_3 : List ℤ := [0, -5, -6, -52, 0, 0, 0, 0, 0, -11, -12, -12, 0, 0, 0, 0, -1, -17, -17, -11, 0, 0, 0, 0, -1, -3, -8, 0, 0, 0, 0, 0, 0, 0, -1, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, -42]
private theorem lpChunk118_3_0 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_1 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 1 = (-5:ℤ) := by decide +kernel
private theorem lpChunk118_3_2 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 2 = (-6:ℤ) := by decide +kernel
private theorem lpChunk118_3_3 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 3 = (-52:ℤ) := by decide +kernel
private theorem lpChunk118_3_4 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_5 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_6 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_7 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_8 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_9 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 9 = (-11:ℤ) := by decide +kernel
private theorem lpChunk118_3_10 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 10 = (-12:ℤ) := by decide +kernel
private theorem lpChunk118_3_11 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 11 = (-12:ℤ) := by decide +kernel
private theorem lpChunk118_3_12 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_13 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_14 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_15 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_16 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk118_3_17 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 17 = (-17:ℤ) := by decide +kernel
private theorem lpChunk118_3_18 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 18 = (-17:ℤ) := by decide +kernel
private theorem lpChunk118_3_19 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 19 = (-11:ℤ) := by decide +kernel
private theorem lpChunk118_3_20 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_21 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_22 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_23 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_24 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 24 = (-1:ℤ) := by decide +kernel
private theorem lpChunk118_3_25 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk118_3_26 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 26 = (-8:ℤ) := by decide +kernel
private theorem lpChunk118_3_27 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_28 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_29 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_30 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_31 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_32 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_33 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_34 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 34 = (-1:ℤ) := by decide +kernel
private theorem lpChunk118_3_35 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 35 = (-4:ℤ) := by decide +kernel
private theorem lpChunk118_3_36 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_37 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_38 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_39 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_40 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_41 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_42 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_43 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_44 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_45 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_46 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_47 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_48 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_49 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk118_3_50 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_51 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_52 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_53 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_54 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_55 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_56 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_57 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_58 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_59 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 59 = (-10:ℤ) := by decide +kernel
private theorem lpChunk118_3_60 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_61 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_62 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_3_63 : lpSparseChunkValue tenOrbitShape118 lpCombo118_3 63 = (-42:ℤ) := by decide +kernel
private theorem lpAll118_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape118 lpCombo118_3 j.val = lpChunkClaim118_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk118_3_0
  · exact lpChunk118_3_1
  · exact lpChunk118_3_2
  · exact lpChunk118_3_3
  · exact lpChunk118_3_4
  · exact lpChunk118_3_5
  · exact lpChunk118_3_6
  · exact lpChunk118_3_7
  · exact lpChunk118_3_8
  · exact lpChunk118_3_9
  · exact lpChunk118_3_10
  · exact lpChunk118_3_11
  · exact lpChunk118_3_12
  · exact lpChunk118_3_13
  · exact lpChunk118_3_14
  · exact lpChunk118_3_15
  · exact lpChunk118_3_16
  · exact lpChunk118_3_17
  · exact lpChunk118_3_18
  · exact lpChunk118_3_19
  · exact lpChunk118_3_20
  · exact lpChunk118_3_21
  · exact lpChunk118_3_22
  · exact lpChunk118_3_23
  · exact lpChunk118_3_24
  · exact lpChunk118_3_25
  · exact lpChunk118_3_26
  · exact lpChunk118_3_27
  · exact lpChunk118_3_28
  · exact lpChunk118_3_29
  · exact lpChunk118_3_30
  · exact lpChunk118_3_31
  · exact lpChunk118_3_32
  · exact lpChunk118_3_33
  · exact lpChunk118_3_34
  · exact lpChunk118_3_35
  · exact lpChunk118_3_36
  · exact lpChunk118_3_37
  · exact lpChunk118_3_38
  · exact lpChunk118_3_39
  · exact lpChunk118_3_40
  · exact lpChunk118_3_41
  · exact lpChunk118_3_42
  · exact lpChunk118_3_43
  · exact lpChunk118_3_44
  · exact lpChunk118_3_45
  · exact lpChunk118_3_46
  · exact lpChunk118_3_47
  · exact lpChunk118_3_48
  · exact lpChunk118_3_49
  · exact lpChunk118_3_50
  · exact lpChunk118_3_51
  · exact lpChunk118_3_52
  · exact lpChunk118_3_53
  · exact lpChunk118_3_54
  · exact lpChunk118_3_55
  · exact lpChunk118_3_56
  · exact lpChunk118_3_57
  · exact lpChunk118_3_58
  · exact lpChunk118_3_59
  · exact lpChunk118_3_60
  · exact lpChunk118_3_61
  · exact lpChunk118_3_62
  · exact lpChunk118_3_63
def lpNode118_3 : ShapeUnsat 10 tenOrbitShape118 lpAssume118_3 := .leaf lpCombo118_3
  (lpPass_from_sparse_chunks tenOrbitShape118 (shapeKnown 10 tenOrbitShape118) lpAssume118_3 lpCombo118_3 (fun j => lpChunkClaim118_3[j]!)
    (by decide +kernel) lpAll118_3 (by decide +kernel))

#print axioms lpNode118_3

end UnionClosedBoundary.FiniteMask
