import CardinalityTenOrbitCert20Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim20_3 : List ℤ := [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, -13, 0, 0, 0, 0, 0, 0, -14, -2, 0, 0, 0, 0, 0, 0, -23, -11, 0, 0, 0, 0, 0, 0, -14, -2, 0, 0, 0, 0, 0, 0, -90, -60, 0, 0, 0, 0, 0, 0, -46, -20, 0, 0, 0, 0, -38, -20]
private theorem lpChunk20_3_0 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk20_3_1 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_2 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_3 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_4 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_5 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_6 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_7 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_8 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_9 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_10 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_11 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_12 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_13 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_14 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_15 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_16 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 16 = (-24:ℤ) := by decide +kernel
private theorem lpChunk20_3_17 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 17 = (-13:ℤ) := by decide +kernel
private theorem lpChunk20_3_18 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_19 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_20 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_21 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_22 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_23 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_24 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 24 = (-14:ℤ) := by decide +kernel
private theorem lpChunk20_3_25 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk20_3_26 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_27 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_28 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_29 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_30 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_31 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_32 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 32 = (-23:ℤ) := by decide +kernel
private theorem lpChunk20_3_33 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 33 = (-11:ℤ) := by decide +kernel
private theorem lpChunk20_3_34 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_35 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_36 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_37 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_38 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_39 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_40 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 40 = (-14:ℤ) := by decide +kernel
private theorem lpChunk20_3_41 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk20_3_42 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_43 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_44 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_45 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_46 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_47 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_48 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 48 = (-90:ℤ) := by decide +kernel
private theorem lpChunk20_3_49 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 49 = (-60:ℤ) := by decide +kernel
private theorem lpChunk20_3_50 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_51 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_52 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_53 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_54 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_55 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_56 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 56 = (-46:ℤ) := by decide +kernel
private theorem lpChunk20_3_57 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 57 = (-20:ℤ) := by decide +kernel
private theorem lpChunk20_3_58 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_59 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_60 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_61 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_3_62 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 62 = (-38:ℤ) := by decide +kernel
private theorem lpChunk20_3_63 : lpSparseChunkValue tenOrbitShape20 lpCombo20_3 63 = (-20:ℤ) := by decide +kernel
private theorem lpAll20_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape20 lpCombo20_3 j.val = lpChunkClaim20_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk20_3_0
  · exact lpChunk20_3_1
  · exact lpChunk20_3_2
  · exact lpChunk20_3_3
  · exact lpChunk20_3_4
  · exact lpChunk20_3_5
  · exact lpChunk20_3_6
  · exact lpChunk20_3_7
  · exact lpChunk20_3_8
  · exact lpChunk20_3_9
  · exact lpChunk20_3_10
  · exact lpChunk20_3_11
  · exact lpChunk20_3_12
  · exact lpChunk20_3_13
  · exact lpChunk20_3_14
  · exact lpChunk20_3_15
  · exact lpChunk20_3_16
  · exact lpChunk20_3_17
  · exact lpChunk20_3_18
  · exact lpChunk20_3_19
  · exact lpChunk20_3_20
  · exact lpChunk20_3_21
  · exact lpChunk20_3_22
  · exact lpChunk20_3_23
  · exact lpChunk20_3_24
  · exact lpChunk20_3_25
  · exact lpChunk20_3_26
  · exact lpChunk20_3_27
  · exact lpChunk20_3_28
  · exact lpChunk20_3_29
  · exact lpChunk20_3_30
  · exact lpChunk20_3_31
  · exact lpChunk20_3_32
  · exact lpChunk20_3_33
  · exact lpChunk20_3_34
  · exact lpChunk20_3_35
  · exact lpChunk20_3_36
  · exact lpChunk20_3_37
  · exact lpChunk20_3_38
  · exact lpChunk20_3_39
  · exact lpChunk20_3_40
  · exact lpChunk20_3_41
  · exact lpChunk20_3_42
  · exact lpChunk20_3_43
  · exact lpChunk20_3_44
  · exact lpChunk20_3_45
  · exact lpChunk20_3_46
  · exact lpChunk20_3_47
  · exact lpChunk20_3_48
  · exact lpChunk20_3_49
  · exact lpChunk20_3_50
  · exact lpChunk20_3_51
  · exact lpChunk20_3_52
  · exact lpChunk20_3_53
  · exact lpChunk20_3_54
  · exact lpChunk20_3_55
  · exact lpChunk20_3_56
  · exact lpChunk20_3_57
  · exact lpChunk20_3_58
  · exact lpChunk20_3_59
  · exact lpChunk20_3_60
  · exact lpChunk20_3_61
  · exact lpChunk20_3_62
  · exact lpChunk20_3_63
def lpNode20_3 : ShapeUnsat 10 tenOrbitShape20 lpAssume20_3 := .leaf lpCombo20_3
  (lpPass_from_sparse_chunks tenOrbitShape20 (shapeKnown 10 tenOrbitShape20) lpAssume20_3 lpCombo20_3 (fun j => lpChunkClaim20_3[j]!)
    (by decide +kernel) lpAll20_3 (by decide +kernel))

#print axioms lpNode20_3

end UnionClosedBoundary.FiniteMask
