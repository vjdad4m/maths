import CardinalityTenOrbitCert10Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim10_3 : List ℤ := [-5, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -23, -8, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -41, -25, -25, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -46, -19, -20, -3, 0, 0, 0, 0, 0, 0, 0, 0, -64, -12, -12, -4]
private theorem lpChunk10_3_0 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 0 = (-5:ℤ) := by decide +kernel
private theorem lpChunk10_3_1 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk10_3_2 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk10_3_3 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_4 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_5 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_6 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_7 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_8 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_9 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_10 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_11 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_12 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_13 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_14 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_15 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_16 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 16 = (-23:ℤ) := by decide +kernel
private theorem lpChunk10_3_17 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 17 = (-8:ℤ) := by decide +kernel
private theorem lpChunk10_3_18 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 18 = (-5:ℤ) := by decide +kernel
private theorem lpChunk10_3_19 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_20 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_21 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_22 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_23 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_24 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_25 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_26 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_27 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_28 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_29 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_30 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_31 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_32 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 32 = (-41:ℤ) := by decide +kernel
private theorem lpChunk10_3_33 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 33 = (-25:ℤ) := by decide +kernel
private theorem lpChunk10_3_34 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 34 = (-25:ℤ) := by decide +kernel
private theorem lpChunk10_3_35 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 35 = (-8:ℤ) := by decide +kernel
private theorem lpChunk10_3_36 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_37 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_38 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_39 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_40 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_41 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_42 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_43 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_44 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_45 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_46 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_47 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_48 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 48 = (-46:ℤ) := by decide +kernel
private theorem lpChunk10_3_49 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 49 = (-19:ℤ) := by decide +kernel
private theorem lpChunk10_3_50 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 50 = (-20:ℤ) := by decide +kernel
private theorem lpChunk10_3_51 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk10_3_52 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_53 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_54 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_55 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_56 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_57 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_58 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_59 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_3_60 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 60 = (-64:ℤ) := by decide +kernel
private theorem lpChunk10_3_61 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 61 = (-12:ℤ) := by decide +kernel
private theorem lpChunk10_3_62 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 62 = (-12:ℤ) := by decide +kernel
private theorem lpChunk10_3_63 : lpSparseChunkValue tenOrbitShape10 lpCombo10_3 63 = (-4:ℤ) := by decide +kernel
private theorem lpAll10_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape10 lpCombo10_3 j.val = lpChunkClaim10_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk10_3_0
  · exact lpChunk10_3_1
  · exact lpChunk10_3_2
  · exact lpChunk10_3_3
  · exact lpChunk10_3_4
  · exact lpChunk10_3_5
  · exact lpChunk10_3_6
  · exact lpChunk10_3_7
  · exact lpChunk10_3_8
  · exact lpChunk10_3_9
  · exact lpChunk10_3_10
  · exact lpChunk10_3_11
  · exact lpChunk10_3_12
  · exact lpChunk10_3_13
  · exact lpChunk10_3_14
  · exact lpChunk10_3_15
  · exact lpChunk10_3_16
  · exact lpChunk10_3_17
  · exact lpChunk10_3_18
  · exact lpChunk10_3_19
  · exact lpChunk10_3_20
  · exact lpChunk10_3_21
  · exact lpChunk10_3_22
  · exact lpChunk10_3_23
  · exact lpChunk10_3_24
  · exact lpChunk10_3_25
  · exact lpChunk10_3_26
  · exact lpChunk10_3_27
  · exact lpChunk10_3_28
  · exact lpChunk10_3_29
  · exact lpChunk10_3_30
  · exact lpChunk10_3_31
  · exact lpChunk10_3_32
  · exact lpChunk10_3_33
  · exact lpChunk10_3_34
  · exact lpChunk10_3_35
  · exact lpChunk10_3_36
  · exact lpChunk10_3_37
  · exact lpChunk10_3_38
  · exact lpChunk10_3_39
  · exact lpChunk10_3_40
  · exact lpChunk10_3_41
  · exact lpChunk10_3_42
  · exact lpChunk10_3_43
  · exact lpChunk10_3_44
  · exact lpChunk10_3_45
  · exact lpChunk10_3_46
  · exact lpChunk10_3_47
  · exact lpChunk10_3_48
  · exact lpChunk10_3_49
  · exact lpChunk10_3_50
  · exact lpChunk10_3_51
  · exact lpChunk10_3_52
  · exact lpChunk10_3_53
  · exact lpChunk10_3_54
  · exact lpChunk10_3_55
  · exact lpChunk10_3_56
  · exact lpChunk10_3_57
  · exact lpChunk10_3_58
  · exact lpChunk10_3_59
  · exact lpChunk10_3_60
  · exact lpChunk10_3_61
  · exact lpChunk10_3_62
  · exact lpChunk10_3_63
def lpNode10_3 : ShapeUnsat 10 tenOrbitShape10 lpAssume10_3 := .leaf lpCombo10_3
  (lpPass_from_sparse_chunks tenOrbitShape10 (shapeKnown 10 tenOrbitShape10) lpAssume10_3 lpCombo10_3 (fun j => lpChunkClaim10_3[j]!)
    (by decide +kernel) lpAll10_3 (by decide +kernel))

#print axioms lpNode10_3

end UnionClosedBoundary.FiniteMask
