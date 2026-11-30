import CardinalityTenOrbitCert9Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim9_5 : List ℤ := [-3, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -59, -21, -20, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -59, -19, -21, -2, 0, 0, 0, 0, 0, 0, 0, 0, -92, -45, -46, -12]
private theorem lpChunk9_5_0 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk9_5_1 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 1 = (-1:ℤ) := by decide +kernel
private theorem lpChunk9_5_2 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk9_5_3 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_4 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_5 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_6 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_7 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_8 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_9 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_10 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_11 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_12 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 12 = (-59:ℤ) := by decide +kernel
private theorem lpChunk9_5_13 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 13 = (-21:ℤ) := by decide +kernel
private theorem lpChunk9_5_14 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 14 = (-20:ℤ) := by decide +kernel
private theorem lpChunk9_5_15 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 15 = (-2:ℤ) := by decide +kernel
private theorem lpChunk9_5_16 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_17 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_18 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_19 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_20 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_21 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_22 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_23 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_24 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_25 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_26 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_27 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_28 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_29 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_30 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_31 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_32 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_33 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_34 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_35 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_36 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_37 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_38 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_39 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_40 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_41 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_42 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_43 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_44 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_45 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_46 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_47 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_48 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 48 = (-59:ℤ) := by decide +kernel
private theorem lpChunk9_5_49 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 49 = (-19:ℤ) := by decide +kernel
private theorem lpChunk9_5_50 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 50 = (-21:ℤ) := by decide +kernel
private theorem lpChunk9_5_51 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk9_5_52 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_53 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_54 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_55 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_56 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_57 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_58 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_59 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_5_60 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 60 = (-92:ℤ) := by decide +kernel
private theorem lpChunk9_5_61 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 61 = (-45:ℤ) := by decide +kernel
private theorem lpChunk9_5_62 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 62 = (-46:ℤ) := by decide +kernel
private theorem lpChunk9_5_63 : lpSparseChunkValue tenOrbitShape9 lpCombo9_5 63 = (-12:ℤ) := by decide +kernel
private theorem lpAll9_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape9 lpCombo9_5 j.val = lpChunkClaim9_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk9_5_0
  · exact lpChunk9_5_1
  · exact lpChunk9_5_2
  · exact lpChunk9_5_3
  · exact lpChunk9_5_4
  · exact lpChunk9_5_5
  · exact lpChunk9_5_6
  · exact lpChunk9_5_7
  · exact lpChunk9_5_8
  · exact lpChunk9_5_9
  · exact lpChunk9_5_10
  · exact lpChunk9_5_11
  · exact lpChunk9_5_12
  · exact lpChunk9_5_13
  · exact lpChunk9_5_14
  · exact lpChunk9_5_15
  · exact lpChunk9_5_16
  · exact lpChunk9_5_17
  · exact lpChunk9_5_18
  · exact lpChunk9_5_19
  · exact lpChunk9_5_20
  · exact lpChunk9_5_21
  · exact lpChunk9_5_22
  · exact lpChunk9_5_23
  · exact lpChunk9_5_24
  · exact lpChunk9_5_25
  · exact lpChunk9_5_26
  · exact lpChunk9_5_27
  · exact lpChunk9_5_28
  · exact lpChunk9_5_29
  · exact lpChunk9_5_30
  · exact lpChunk9_5_31
  · exact lpChunk9_5_32
  · exact lpChunk9_5_33
  · exact lpChunk9_5_34
  · exact lpChunk9_5_35
  · exact lpChunk9_5_36
  · exact lpChunk9_5_37
  · exact lpChunk9_5_38
  · exact lpChunk9_5_39
  · exact lpChunk9_5_40
  · exact lpChunk9_5_41
  · exact lpChunk9_5_42
  · exact lpChunk9_5_43
  · exact lpChunk9_5_44
  · exact lpChunk9_5_45
  · exact lpChunk9_5_46
  · exact lpChunk9_5_47
  · exact lpChunk9_5_48
  · exact lpChunk9_5_49
  · exact lpChunk9_5_50
  · exact lpChunk9_5_51
  · exact lpChunk9_5_52
  · exact lpChunk9_5_53
  · exact lpChunk9_5_54
  · exact lpChunk9_5_55
  · exact lpChunk9_5_56
  · exact lpChunk9_5_57
  · exact lpChunk9_5_58
  · exact lpChunk9_5_59
  · exact lpChunk9_5_60
  · exact lpChunk9_5_61
  · exact lpChunk9_5_62
  · exact lpChunk9_5_63
def lpNode9_5 : ShapeUnsat 10 tenOrbitShape9 lpAssume9_5 := .leaf lpCombo9_5
  (lpPass_from_sparse_chunks tenOrbitShape9 (shapeKnown 10 tenOrbitShape9) lpAssume9_5 lpCombo9_5 (fun j => lpChunkClaim9_5[j]!)
    (by decide +kernel) lpAll9_5 (by decide +kernel))

#print axioms lpNode9_5

end UnionClosedBoundary.FiniteMask
