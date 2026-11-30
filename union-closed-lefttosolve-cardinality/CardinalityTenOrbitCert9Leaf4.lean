import CardinalityTenOrbitCert9Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim9_4 : List ℤ := [-3, -3, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, -6, -5, -3, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -13, -13, -11, -7, 0, 0, 0, 0, 0, 0, 0, 0, -19, -16, -16, -24]
private theorem lpChunk9_4_0 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk9_4_1 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 1 = (-3:ℤ) := by decide +kernel
private theorem lpChunk9_4_2 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk9_4_3 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 3 = (-1:ℤ) := by decide +kernel
private theorem lpChunk9_4_4 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_5 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_6 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_7 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_8 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_9 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_10 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_11 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_12 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 12 = (-6:ℤ) := by decide +kernel
private theorem lpChunk9_4_13 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 13 = (-5:ℤ) := by decide +kernel
private theorem lpChunk9_4_14 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 14 = (-3:ℤ) := by decide +kernel
private theorem lpChunk9_4_15 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 15 = (-2:ℤ) := by decide +kernel
private theorem lpChunk9_4_16 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_17 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_18 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_19 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_20 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_21 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_22 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_23 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_24 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_25 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_26 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_27 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_28 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_29 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_30 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_31 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_32 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_33 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_34 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_35 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_36 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_37 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_38 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_39 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_40 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_41 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_42 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_43 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_44 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_45 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_46 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_47 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_48 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 48 = (-13:ℤ) := by decide +kernel
private theorem lpChunk9_4_49 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 49 = (-13:ℤ) := by decide +kernel
private theorem lpChunk9_4_50 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 50 = (-11:ℤ) := by decide +kernel
private theorem lpChunk9_4_51 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 51 = (-7:ℤ) := by decide +kernel
private theorem lpChunk9_4_52 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_53 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_54 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_55 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_56 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_57 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_58 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_59 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_4_60 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 60 = (-19:ℤ) := by decide +kernel
private theorem lpChunk9_4_61 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 61 = (-16:ℤ) := by decide +kernel
private theorem lpChunk9_4_62 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 62 = (-16:ℤ) := by decide +kernel
private theorem lpChunk9_4_63 : lpSparseChunkValue tenOrbitShape9 lpCombo9_4 63 = (-24:ℤ) := by decide +kernel
private theorem lpAll9_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape9 lpCombo9_4 j.val = lpChunkClaim9_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk9_4_0
  · exact lpChunk9_4_1
  · exact lpChunk9_4_2
  · exact lpChunk9_4_3
  · exact lpChunk9_4_4
  · exact lpChunk9_4_5
  · exact lpChunk9_4_6
  · exact lpChunk9_4_7
  · exact lpChunk9_4_8
  · exact lpChunk9_4_9
  · exact lpChunk9_4_10
  · exact lpChunk9_4_11
  · exact lpChunk9_4_12
  · exact lpChunk9_4_13
  · exact lpChunk9_4_14
  · exact lpChunk9_4_15
  · exact lpChunk9_4_16
  · exact lpChunk9_4_17
  · exact lpChunk9_4_18
  · exact lpChunk9_4_19
  · exact lpChunk9_4_20
  · exact lpChunk9_4_21
  · exact lpChunk9_4_22
  · exact lpChunk9_4_23
  · exact lpChunk9_4_24
  · exact lpChunk9_4_25
  · exact lpChunk9_4_26
  · exact lpChunk9_4_27
  · exact lpChunk9_4_28
  · exact lpChunk9_4_29
  · exact lpChunk9_4_30
  · exact lpChunk9_4_31
  · exact lpChunk9_4_32
  · exact lpChunk9_4_33
  · exact lpChunk9_4_34
  · exact lpChunk9_4_35
  · exact lpChunk9_4_36
  · exact lpChunk9_4_37
  · exact lpChunk9_4_38
  · exact lpChunk9_4_39
  · exact lpChunk9_4_40
  · exact lpChunk9_4_41
  · exact lpChunk9_4_42
  · exact lpChunk9_4_43
  · exact lpChunk9_4_44
  · exact lpChunk9_4_45
  · exact lpChunk9_4_46
  · exact lpChunk9_4_47
  · exact lpChunk9_4_48
  · exact lpChunk9_4_49
  · exact lpChunk9_4_50
  · exact lpChunk9_4_51
  · exact lpChunk9_4_52
  · exact lpChunk9_4_53
  · exact lpChunk9_4_54
  · exact lpChunk9_4_55
  · exact lpChunk9_4_56
  · exact lpChunk9_4_57
  · exact lpChunk9_4_58
  · exact lpChunk9_4_59
  · exact lpChunk9_4_60
  · exact lpChunk9_4_61
  · exact lpChunk9_4_62
  · exact lpChunk9_4_63
def lpNode9_4 : ShapeUnsat 10 tenOrbitShape9 lpAssume9_4 := .leaf lpCombo9_4
  (lpPass_from_sparse_chunks tenOrbitShape9 (shapeKnown 10 tenOrbitShape9) lpAssume9_4 lpCombo9_4 (fun j => lpChunkClaim9_4[j]!)
    (by decide +kernel) lpAll9_4 (by decide +kernel))

#print axioms lpNode9_4

end UnionClosedBoundary.FiniteMask
