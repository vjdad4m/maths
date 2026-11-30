import CardinalityTenOrbitCert4Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim4_3 : List ℤ := [-24, -26, -25, -15, -26, -17, -15, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, -9, -9, -1, -9, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -29, -14, -14, 0, -14, -1, 0, 0]
private theorem lpChunk4_3_0 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 0 = (-24:ℤ) := by decide +kernel
private theorem lpChunk4_3_1 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 1 = (-26:ℤ) := by decide +kernel
private theorem lpChunk4_3_2 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 2 = (-25:ℤ) := by decide +kernel
private theorem lpChunk4_3_3 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 3 = (-15:ℤ) := by decide +kernel
private theorem lpChunk4_3_4 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 4 = (-26:ℤ) := by decide +kernel
private theorem lpChunk4_3_5 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 5 = (-17:ℤ) := by decide +kernel
private theorem lpChunk4_3_6 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 6 = (-15:ℤ) := by decide +kernel
private theorem lpChunk4_3_7 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 7 = (-3:ℤ) := by decide +kernel
private theorem lpChunk4_3_8 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_9 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_10 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_11 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_12 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_13 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_14 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_15 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_16 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_17 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_18 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_19 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_20 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_21 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_22 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_23 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_24 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_25 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_26 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_27 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_28 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_29 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_30 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_31 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_32 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 32 = (-12:ℤ) := by decide +kernel
private theorem lpChunk4_3_33 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 33 = (-9:ℤ) := by decide +kernel
private theorem lpChunk4_3_34 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 34 = (-9:ℤ) := by decide +kernel
private theorem lpChunk4_3_35 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 35 = (-1:ℤ) := by decide +kernel
private theorem lpChunk4_3_36 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 36 = (-9:ℤ) := by decide +kernel
private theorem lpChunk4_3_37 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 37 = (-1:ℤ) := by decide +kernel
private theorem lpChunk4_3_38 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 38 = (-1:ℤ) := by decide +kernel
private theorem lpChunk4_3_39 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_40 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_41 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_42 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_43 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_44 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_45 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_46 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_47 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_48 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_49 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_50 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_51 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_52 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_53 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_54 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_55 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_56 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 56 = (-29:ℤ) := by decide +kernel
private theorem lpChunk4_3_57 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 57 = (-14:ℤ) := by decide +kernel
private theorem lpChunk4_3_58 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 58 = (-14:ℤ) := by decide +kernel
private theorem lpChunk4_3_59 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_60 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 60 = (-14:ℤ) := by decide +kernel
private theorem lpChunk4_3_61 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 61 = (-1:ℤ) := by decide +kernel
private theorem lpChunk4_3_62 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_3_63 : lpSparseChunkValue tenOrbitShape4 lpCombo4_3 63 = (0:ℤ) := by decide +kernel
private theorem lpAll4_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape4 lpCombo4_3 j.val = lpChunkClaim4_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk4_3_0
  · exact lpChunk4_3_1
  · exact lpChunk4_3_2
  · exact lpChunk4_3_3
  · exact lpChunk4_3_4
  · exact lpChunk4_3_5
  · exact lpChunk4_3_6
  · exact lpChunk4_3_7
  · exact lpChunk4_3_8
  · exact lpChunk4_3_9
  · exact lpChunk4_3_10
  · exact lpChunk4_3_11
  · exact lpChunk4_3_12
  · exact lpChunk4_3_13
  · exact lpChunk4_3_14
  · exact lpChunk4_3_15
  · exact lpChunk4_3_16
  · exact lpChunk4_3_17
  · exact lpChunk4_3_18
  · exact lpChunk4_3_19
  · exact lpChunk4_3_20
  · exact lpChunk4_3_21
  · exact lpChunk4_3_22
  · exact lpChunk4_3_23
  · exact lpChunk4_3_24
  · exact lpChunk4_3_25
  · exact lpChunk4_3_26
  · exact lpChunk4_3_27
  · exact lpChunk4_3_28
  · exact lpChunk4_3_29
  · exact lpChunk4_3_30
  · exact lpChunk4_3_31
  · exact lpChunk4_3_32
  · exact lpChunk4_3_33
  · exact lpChunk4_3_34
  · exact lpChunk4_3_35
  · exact lpChunk4_3_36
  · exact lpChunk4_3_37
  · exact lpChunk4_3_38
  · exact lpChunk4_3_39
  · exact lpChunk4_3_40
  · exact lpChunk4_3_41
  · exact lpChunk4_3_42
  · exact lpChunk4_3_43
  · exact lpChunk4_3_44
  · exact lpChunk4_3_45
  · exact lpChunk4_3_46
  · exact lpChunk4_3_47
  · exact lpChunk4_3_48
  · exact lpChunk4_3_49
  · exact lpChunk4_3_50
  · exact lpChunk4_3_51
  · exact lpChunk4_3_52
  · exact lpChunk4_3_53
  · exact lpChunk4_3_54
  · exact lpChunk4_3_55
  · exact lpChunk4_3_56
  · exact lpChunk4_3_57
  · exact lpChunk4_3_58
  · exact lpChunk4_3_59
  · exact lpChunk4_3_60
  · exact lpChunk4_3_61
  · exact lpChunk4_3_62
  · exact lpChunk4_3_63
def lpNode4_3 : ShapeUnsat 10 tenOrbitShape4 lpAssume4_3 := .leaf lpCombo4_3
  (lpPass_from_sparse_chunks tenOrbitShape4 (shapeKnown 10 tenOrbitShape4) lpAssume4_3 lpCombo4_3 (fun j => lpChunkClaim4_3[j]!)
    (by decide +kernel) lpAll4_3 (by decide +kernel))

#print axioms lpNode4_3

end UnionClosedBoundary.FiniteMask
