import CardinalityTenOrbitCert10Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim10_2 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -9, -9, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -19, -6, -6, -9]
private theorem lpChunk10_2_0 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_1 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_2 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_3 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_4 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_5 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_6 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_7 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_8 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_9 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_10 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_11 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_12 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_13 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_14 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_15 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_16 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_17 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_18 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_19 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_20 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_21 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_22 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_23 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_24 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_25 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_26 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_27 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_28 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_29 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_30 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_31 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_32 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 32 = (-9:ℤ) := by decide +kernel
private theorem lpChunk10_2_33 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 33 = (-9:ℤ) := by decide +kernel
private theorem lpChunk10_2_34 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 34 = (-9:ℤ) := by decide +kernel
private theorem lpChunk10_2_35 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 35 = (-5:ℤ) := by decide +kernel
private theorem lpChunk10_2_36 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_37 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_38 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_39 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_40 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_41 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_42 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_43 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_44 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_45 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_46 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_47 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_48 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 48 = (-8:ℤ) := by decide +kernel
private theorem lpChunk10_2_49 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk10_2_50 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk10_2_51 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_52 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_53 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_54 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_55 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_56 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_57 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_58 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_59 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk10_2_60 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 60 = (-19:ℤ) := by decide +kernel
private theorem lpChunk10_2_61 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 61 = (-6:ℤ) := by decide +kernel
private theorem lpChunk10_2_62 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 62 = (-6:ℤ) := by decide +kernel
private theorem lpChunk10_2_63 : lpSparseChunkValue tenOrbitShape10 lpCombo10_2 63 = (-9:ℤ) := by decide +kernel
private theorem lpAll10_2 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape10 lpCombo10_2 j.val = lpChunkClaim10_2[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk10_2_0
  · exact lpChunk10_2_1
  · exact lpChunk10_2_2
  · exact lpChunk10_2_3
  · exact lpChunk10_2_4
  · exact lpChunk10_2_5
  · exact lpChunk10_2_6
  · exact lpChunk10_2_7
  · exact lpChunk10_2_8
  · exact lpChunk10_2_9
  · exact lpChunk10_2_10
  · exact lpChunk10_2_11
  · exact lpChunk10_2_12
  · exact lpChunk10_2_13
  · exact lpChunk10_2_14
  · exact lpChunk10_2_15
  · exact lpChunk10_2_16
  · exact lpChunk10_2_17
  · exact lpChunk10_2_18
  · exact lpChunk10_2_19
  · exact lpChunk10_2_20
  · exact lpChunk10_2_21
  · exact lpChunk10_2_22
  · exact lpChunk10_2_23
  · exact lpChunk10_2_24
  · exact lpChunk10_2_25
  · exact lpChunk10_2_26
  · exact lpChunk10_2_27
  · exact lpChunk10_2_28
  · exact lpChunk10_2_29
  · exact lpChunk10_2_30
  · exact lpChunk10_2_31
  · exact lpChunk10_2_32
  · exact lpChunk10_2_33
  · exact lpChunk10_2_34
  · exact lpChunk10_2_35
  · exact lpChunk10_2_36
  · exact lpChunk10_2_37
  · exact lpChunk10_2_38
  · exact lpChunk10_2_39
  · exact lpChunk10_2_40
  · exact lpChunk10_2_41
  · exact lpChunk10_2_42
  · exact lpChunk10_2_43
  · exact lpChunk10_2_44
  · exact lpChunk10_2_45
  · exact lpChunk10_2_46
  · exact lpChunk10_2_47
  · exact lpChunk10_2_48
  · exact lpChunk10_2_49
  · exact lpChunk10_2_50
  · exact lpChunk10_2_51
  · exact lpChunk10_2_52
  · exact lpChunk10_2_53
  · exact lpChunk10_2_54
  · exact lpChunk10_2_55
  · exact lpChunk10_2_56
  · exact lpChunk10_2_57
  · exact lpChunk10_2_58
  · exact lpChunk10_2_59
  · exact lpChunk10_2_60
  · exact lpChunk10_2_61
  · exact lpChunk10_2_62
  · exact lpChunk10_2_63
def lpNode10_2 : ShapeUnsat 10 tenOrbitShape10 lpAssume10_2 := .leaf lpCombo10_2
  (lpPass_from_sparse_chunks tenOrbitShape10 (shapeKnown 10 tenOrbitShape10) lpAssume10_2 lpCombo10_2 (fun j => lpChunkClaim10_2[j]!)
    (by decide +kernel) lpAll10_2 (by decide +kernel))

#print axioms lpNode10_2

end UnionClosedBoundary.FiniteMask
