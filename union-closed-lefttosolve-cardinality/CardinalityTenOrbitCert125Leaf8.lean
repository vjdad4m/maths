import CardinalityTenOrbitCert125Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim125_8 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, -13, -12, -3, -23, -11, -11, -2, -22, -14, -11, -2, -26, -9, -12, -5]
private theorem lpChunk125_8_0 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_1 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_2 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_3 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_4 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_5 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_6 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_7 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_8 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk125_8_9 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_10 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_11 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_12 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_8_13 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_14 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_15 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_16 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_17 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_18 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_19 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_20 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_21 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_22 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_23 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_24 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_25 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_26 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_27 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_28 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_29 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_30 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_31 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_32 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_33 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_34 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_35 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_36 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_37 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_38 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_39 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_40 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_41 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_42 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_43 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_44 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_45 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_46 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_47 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_8_48 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 48 = (-16:ℤ) := by decide +kernel
private theorem lpChunk125_8_49 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 49 = (-13:ℤ) := by decide +kernel
private theorem lpChunk125_8_50 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 50 = (-12:ℤ) := by decide +kernel
private theorem lpChunk125_8_51 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk125_8_52 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 52 = (-23:ℤ) := by decide +kernel
private theorem lpChunk125_8_53 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 53 = (-11:ℤ) := by decide +kernel
private theorem lpChunk125_8_54 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 54 = (-11:ℤ) := by decide +kernel
private theorem lpChunk125_8_55 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 55 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_8_56 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 56 = (-22:ℤ) := by decide +kernel
private theorem lpChunk125_8_57 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 57 = (-14:ℤ) := by decide +kernel
private theorem lpChunk125_8_58 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 58 = (-11:ℤ) := by decide +kernel
private theorem lpChunk125_8_59 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 59 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_8_60 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 60 = (-26:ℤ) := by decide +kernel
private theorem lpChunk125_8_61 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 61 = (-9:ℤ) := by decide +kernel
private theorem lpChunk125_8_62 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 62 = (-12:ℤ) := by decide +kernel
private theorem lpChunk125_8_63 : lpSparseChunkValue tenOrbitShape125 lpCombo125_8 63 = (-5:ℤ) := by decide +kernel
private theorem lpAll125_8 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape125 lpCombo125_8 j.val = lpChunkClaim125_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk125_8_0
  · exact lpChunk125_8_1
  · exact lpChunk125_8_2
  · exact lpChunk125_8_3
  · exact lpChunk125_8_4
  · exact lpChunk125_8_5
  · exact lpChunk125_8_6
  · exact lpChunk125_8_7
  · exact lpChunk125_8_8
  · exact lpChunk125_8_9
  · exact lpChunk125_8_10
  · exact lpChunk125_8_11
  · exact lpChunk125_8_12
  · exact lpChunk125_8_13
  · exact lpChunk125_8_14
  · exact lpChunk125_8_15
  · exact lpChunk125_8_16
  · exact lpChunk125_8_17
  · exact lpChunk125_8_18
  · exact lpChunk125_8_19
  · exact lpChunk125_8_20
  · exact lpChunk125_8_21
  · exact lpChunk125_8_22
  · exact lpChunk125_8_23
  · exact lpChunk125_8_24
  · exact lpChunk125_8_25
  · exact lpChunk125_8_26
  · exact lpChunk125_8_27
  · exact lpChunk125_8_28
  · exact lpChunk125_8_29
  · exact lpChunk125_8_30
  · exact lpChunk125_8_31
  · exact lpChunk125_8_32
  · exact lpChunk125_8_33
  · exact lpChunk125_8_34
  · exact lpChunk125_8_35
  · exact lpChunk125_8_36
  · exact lpChunk125_8_37
  · exact lpChunk125_8_38
  · exact lpChunk125_8_39
  · exact lpChunk125_8_40
  · exact lpChunk125_8_41
  · exact lpChunk125_8_42
  · exact lpChunk125_8_43
  · exact lpChunk125_8_44
  · exact lpChunk125_8_45
  · exact lpChunk125_8_46
  · exact lpChunk125_8_47
  · exact lpChunk125_8_48
  · exact lpChunk125_8_49
  · exact lpChunk125_8_50
  · exact lpChunk125_8_51
  · exact lpChunk125_8_52
  · exact lpChunk125_8_53
  · exact lpChunk125_8_54
  · exact lpChunk125_8_55
  · exact lpChunk125_8_56
  · exact lpChunk125_8_57
  · exact lpChunk125_8_58
  · exact lpChunk125_8_59
  · exact lpChunk125_8_60
  · exact lpChunk125_8_61
  · exact lpChunk125_8_62
  · exact lpChunk125_8_63
def lpNode125_8 : ShapeUnsat 10 tenOrbitShape125 lpAssume125_8 := .leaf lpCombo125_8
  (lpPass_from_sparse_chunks tenOrbitShape125 (shapeKnown 10 tenOrbitShape125) lpAssume125_8 lpCombo125_8 (fun j => lpChunkClaim125_8[j]!)
    (by decide +kernel) lpAll125_8 (by decide +kernel))

#print axioms lpNode125_8

end UnionClosedBoundary.FiniteMask
