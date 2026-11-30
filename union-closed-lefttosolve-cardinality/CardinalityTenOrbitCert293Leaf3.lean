import CardinalityTenOrbitCert293Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim293_3 : List ℤ := [-6, 0, 0, 0, 0, 0, 0, 0, -8, 0, -2, 0, 0, 0, 0, 0, -13, 0, -1, 0, -1, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, -12, 0, -2, 0, -1, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, -21, 0, -5, 0, -4, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk293_3_0 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk293_3_1 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_2 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_3 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_4 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_5 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_6 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_7 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_8 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 8 = (-8:ℤ) := by decide +kernel
private theorem lpChunk293_3_9 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_10 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 10 = (-2:ℤ) := by decide +kernel
private theorem lpChunk293_3_11 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_12 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_13 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_14 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_15 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_16 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 16 = (-13:ℤ) := by decide +kernel
private theorem lpChunk293_3_17 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_18 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk293_3_19 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_20 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk293_3_21 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_22 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_23 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_24 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 24 = (-6:ℤ) := by decide +kernel
private theorem lpChunk293_3_25 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_26 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_27 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_28 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_29 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_30 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_31 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_32 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 32 = (-12:ℤ) := by decide +kernel
private theorem lpChunk293_3_33 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_34 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 34 = (-2:ℤ) := by decide +kernel
private theorem lpChunk293_3_35 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_36 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 36 = (-1:ℤ) := by decide +kernel
private theorem lpChunk293_3_37 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_38 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_39 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_40 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 40 = (-7:ℤ) := by decide +kernel
private theorem lpChunk293_3_41 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_42 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_43 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_44 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_45 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_46 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_47 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_48 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 48 = (-21:ℤ) := by decide +kernel
private theorem lpChunk293_3_49 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_50 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 50 = (-5:ℤ) := by decide +kernel
private theorem lpChunk293_3_51 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_52 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 52 = (-4:ℤ) := by decide +kernel
private theorem lpChunk293_3_53 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_54 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_55 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_56 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 56 = (-10:ℤ) := by decide +kernel
private theorem lpChunk293_3_57 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_58 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_59 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_60 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_61 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_62 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk293_3_63 : lpSparseChunkValue tenOrbitShape293 lpCombo293_3 63 = (0:ℤ) := by decide +kernel
private theorem lpAll293_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape293 lpCombo293_3 j.val = lpChunkClaim293_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk293_3_0
  · exact lpChunk293_3_1
  · exact lpChunk293_3_2
  · exact lpChunk293_3_3
  · exact lpChunk293_3_4
  · exact lpChunk293_3_5
  · exact lpChunk293_3_6
  · exact lpChunk293_3_7
  · exact lpChunk293_3_8
  · exact lpChunk293_3_9
  · exact lpChunk293_3_10
  · exact lpChunk293_3_11
  · exact lpChunk293_3_12
  · exact lpChunk293_3_13
  · exact lpChunk293_3_14
  · exact lpChunk293_3_15
  · exact lpChunk293_3_16
  · exact lpChunk293_3_17
  · exact lpChunk293_3_18
  · exact lpChunk293_3_19
  · exact lpChunk293_3_20
  · exact lpChunk293_3_21
  · exact lpChunk293_3_22
  · exact lpChunk293_3_23
  · exact lpChunk293_3_24
  · exact lpChunk293_3_25
  · exact lpChunk293_3_26
  · exact lpChunk293_3_27
  · exact lpChunk293_3_28
  · exact lpChunk293_3_29
  · exact lpChunk293_3_30
  · exact lpChunk293_3_31
  · exact lpChunk293_3_32
  · exact lpChunk293_3_33
  · exact lpChunk293_3_34
  · exact lpChunk293_3_35
  · exact lpChunk293_3_36
  · exact lpChunk293_3_37
  · exact lpChunk293_3_38
  · exact lpChunk293_3_39
  · exact lpChunk293_3_40
  · exact lpChunk293_3_41
  · exact lpChunk293_3_42
  · exact lpChunk293_3_43
  · exact lpChunk293_3_44
  · exact lpChunk293_3_45
  · exact lpChunk293_3_46
  · exact lpChunk293_3_47
  · exact lpChunk293_3_48
  · exact lpChunk293_3_49
  · exact lpChunk293_3_50
  · exact lpChunk293_3_51
  · exact lpChunk293_3_52
  · exact lpChunk293_3_53
  · exact lpChunk293_3_54
  · exact lpChunk293_3_55
  · exact lpChunk293_3_56
  · exact lpChunk293_3_57
  · exact lpChunk293_3_58
  · exact lpChunk293_3_59
  · exact lpChunk293_3_60
  · exact lpChunk293_3_61
  · exact lpChunk293_3_62
  · exact lpChunk293_3_63
def lpNode293_3 : ShapeUnsat 10 tenOrbitShape293 lpAssume293_3 := .leaf lpCombo293_3
  (lpPass_from_sparse_chunks tenOrbitShape293 (shapeKnown 10 tenOrbitShape293) lpAssume293_3 lpCombo293_3 (fun j => lpChunkClaim293_3[j]!)
    (by decide +kernel) lpAll293_3 (by decide +kernel))

#print axioms lpNode293_3

end UnionClosedBoundary.FiniteMask
