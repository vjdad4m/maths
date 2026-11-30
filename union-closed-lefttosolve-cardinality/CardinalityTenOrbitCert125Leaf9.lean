import CardinalityTenOrbitCert125Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim125_9 : List ℤ := [-5, -30, -9, -30, -9, -30, -7, -13, -9, -30, -8, -12, -6, -15, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, -17, -2, -6, -2, -7, 0, 0, -3, -6, 0, 0, 0, 0, 0, 0]
private theorem lpChunk125_9_0 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 0 = (-5:ℤ) := by decide +kernel
private theorem lpChunk125_9_1 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 1 = (-30:ℤ) := by decide +kernel
private theorem lpChunk125_9_2 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 2 = (-9:ℤ) := by decide +kernel
private theorem lpChunk125_9_3 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 3 = (-30:ℤ) := by decide +kernel
private theorem lpChunk125_9_4 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk125_9_5 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 5 = (-30:ℤ) := by decide +kernel
private theorem lpChunk125_9_6 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 6 = (-7:ℤ) := by decide +kernel
private theorem lpChunk125_9_7 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 7 = (-13:ℤ) := by decide +kernel
private theorem lpChunk125_9_8 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 8 = (-9:ℤ) := by decide +kernel
private theorem lpChunk125_9_9 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 9 = (-30:ℤ) := by decide +kernel
private theorem lpChunk125_9_10 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 10 = (-8:ℤ) := by decide +kernel
private theorem lpChunk125_9_11 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 11 = (-12:ℤ) := by decide +kernel
private theorem lpChunk125_9_12 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 12 = (-6:ℤ) := by decide +kernel
private theorem lpChunk125_9_13 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 13 = (-15:ℤ) := by decide +kernel
private theorem lpChunk125_9_14 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_15 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 15 = (-3:ℤ) := by decide +kernel
private theorem lpChunk125_9_16 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_17 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_18 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_19 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_20 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_21 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_22 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_23 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_24 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_25 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_26 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_27 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_28 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_29 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_30 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_31 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_32 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_33 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_34 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_35 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_36 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_37 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_38 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_39 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_40 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_41 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_42 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_43 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_44 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_45 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_46 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_47 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_48 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 48 = (-11:ℤ) := by decide +kernel
private theorem lpChunk125_9_49 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 49 = (-17:ℤ) := by decide +kernel
private theorem lpChunk125_9_50 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_9_51 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 51 = (-6:ℤ) := by decide +kernel
private theorem lpChunk125_9_52 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_9_53 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 53 = (-7:ℤ) := by decide +kernel
private theorem lpChunk125_9_54 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_55 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_56 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk125_9_57 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 57 = (-6:ℤ) := by decide +kernel
private theorem lpChunk125_9_58 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_59 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_60 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_61 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_62 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_9_63 : lpSparseChunkValue tenOrbitShape125 lpCombo125_9 63 = (0:ℤ) := by decide +kernel
private theorem lpAll125_9 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape125 lpCombo125_9 j.val = lpChunkClaim125_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk125_9_0
  · exact lpChunk125_9_1
  · exact lpChunk125_9_2
  · exact lpChunk125_9_3
  · exact lpChunk125_9_4
  · exact lpChunk125_9_5
  · exact lpChunk125_9_6
  · exact lpChunk125_9_7
  · exact lpChunk125_9_8
  · exact lpChunk125_9_9
  · exact lpChunk125_9_10
  · exact lpChunk125_9_11
  · exact lpChunk125_9_12
  · exact lpChunk125_9_13
  · exact lpChunk125_9_14
  · exact lpChunk125_9_15
  · exact lpChunk125_9_16
  · exact lpChunk125_9_17
  · exact lpChunk125_9_18
  · exact lpChunk125_9_19
  · exact lpChunk125_9_20
  · exact lpChunk125_9_21
  · exact lpChunk125_9_22
  · exact lpChunk125_9_23
  · exact lpChunk125_9_24
  · exact lpChunk125_9_25
  · exact lpChunk125_9_26
  · exact lpChunk125_9_27
  · exact lpChunk125_9_28
  · exact lpChunk125_9_29
  · exact lpChunk125_9_30
  · exact lpChunk125_9_31
  · exact lpChunk125_9_32
  · exact lpChunk125_9_33
  · exact lpChunk125_9_34
  · exact lpChunk125_9_35
  · exact lpChunk125_9_36
  · exact lpChunk125_9_37
  · exact lpChunk125_9_38
  · exact lpChunk125_9_39
  · exact lpChunk125_9_40
  · exact lpChunk125_9_41
  · exact lpChunk125_9_42
  · exact lpChunk125_9_43
  · exact lpChunk125_9_44
  · exact lpChunk125_9_45
  · exact lpChunk125_9_46
  · exact lpChunk125_9_47
  · exact lpChunk125_9_48
  · exact lpChunk125_9_49
  · exact lpChunk125_9_50
  · exact lpChunk125_9_51
  · exact lpChunk125_9_52
  · exact lpChunk125_9_53
  · exact lpChunk125_9_54
  · exact lpChunk125_9_55
  · exact lpChunk125_9_56
  · exact lpChunk125_9_57
  · exact lpChunk125_9_58
  · exact lpChunk125_9_59
  · exact lpChunk125_9_60
  · exact lpChunk125_9_61
  · exact lpChunk125_9_62
  · exact lpChunk125_9_63
def lpNode125_9 : ShapeUnsat 10 tenOrbitShape125 lpAssume125_9 := .leaf lpCombo125_9
  (lpPass_from_sparse_chunks tenOrbitShape125 (shapeKnown 10 tenOrbitShape125) lpAssume125_9 lpCombo125_9 (fun j => lpChunkClaim125_9[j]!)
    (by decide +kernel) lpAll125_9 (by decide +kernel))

#print axioms lpNode125_9

end UnionClosedBoundary.FiniteMask
