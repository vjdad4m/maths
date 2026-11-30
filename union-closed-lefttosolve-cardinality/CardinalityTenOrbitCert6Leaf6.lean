import CardinalityTenOrbitCert6Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim6_6 : List ℤ := [-6, -13, -13, -23, 0, 0, 0, 0, -14, -6, -6, 0, -19, -19, -30, -33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, -8, -13, -14, -23, 0, 0, 0, 0, -6, 0, 0, -18, -21, -28, -28, -63]
private theorem lpChunk6_6_0 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk6_6_1 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 1 = (-13:ℤ) := by decide +kernel
private theorem lpChunk6_6_2 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 2 = (-13:ℤ) := by decide +kernel
private theorem lpChunk6_6_3 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 3 = (-23:ℤ) := by decide +kernel
private theorem lpChunk6_6_4 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_5 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_6 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_7 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_8 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 8 = (-14:ℤ) := by decide +kernel
private theorem lpChunk6_6_9 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 9 = (-6:ℤ) := by decide +kernel
private theorem lpChunk6_6_10 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 10 = (-6:ℤ) := by decide +kernel
private theorem lpChunk6_6_11 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_12 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 12 = (-19:ℤ) := by decide +kernel
private theorem lpChunk6_6_13 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 13 = (-19:ℤ) := by decide +kernel
private theorem lpChunk6_6_14 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 14 = (-30:ℤ) := by decide +kernel
private theorem lpChunk6_6_15 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 15 = (-33:ℤ) := by decide +kernel
private theorem lpChunk6_6_16 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_17 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_18 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_19 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_20 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_21 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_22 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_23 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_24 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_25 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_26 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_27 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_28 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_29 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_30 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_31 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_32 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_33 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_34 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_35 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk6_6_36 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_37 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_38 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_39 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_40 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_41 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_42 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_43 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_44 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_45 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_46 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_47 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 47 = (-18:ℤ) := by decide +kernel
private theorem lpChunk6_6_48 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 48 = (-8:ℤ) := by decide +kernel
private theorem lpChunk6_6_49 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 49 = (-13:ℤ) := by decide +kernel
private theorem lpChunk6_6_50 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 50 = (-14:ℤ) := by decide +kernel
private theorem lpChunk6_6_51 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 51 = (-23:ℤ) := by decide +kernel
private theorem lpChunk6_6_52 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_53 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_54 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_55 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_56 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 56 = (-6:ℤ) := by decide +kernel
private theorem lpChunk6_6_57 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_58 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_6_59 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 59 = (-18:ℤ) := by decide +kernel
private theorem lpChunk6_6_60 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 60 = (-21:ℤ) := by decide +kernel
private theorem lpChunk6_6_61 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 61 = (-28:ℤ) := by decide +kernel
private theorem lpChunk6_6_62 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 62 = (-28:ℤ) := by decide +kernel
private theorem lpChunk6_6_63 : lpSparseChunkValue tenOrbitShape6 lpCombo6_6 63 = (-63:ℤ) := by decide +kernel
private theorem lpAll6_6 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape6 lpCombo6_6 j.val = lpChunkClaim6_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk6_6_0
  · exact lpChunk6_6_1
  · exact lpChunk6_6_2
  · exact lpChunk6_6_3
  · exact lpChunk6_6_4
  · exact lpChunk6_6_5
  · exact lpChunk6_6_6
  · exact lpChunk6_6_7
  · exact lpChunk6_6_8
  · exact lpChunk6_6_9
  · exact lpChunk6_6_10
  · exact lpChunk6_6_11
  · exact lpChunk6_6_12
  · exact lpChunk6_6_13
  · exact lpChunk6_6_14
  · exact lpChunk6_6_15
  · exact lpChunk6_6_16
  · exact lpChunk6_6_17
  · exact lpChunk6_6_18
  · exact lpChunk6_6_19
  · exact lpChunk6_6_20
  · exact lpChunk6_6_21
  · exact lpChunk6_6_22
  · exact lpChunk6_6_23
  · exact lpChunk6_6_24
  · exact lpChunk6_6_25
  · exact lpChunk6_6_26
  · exact lpChunk6_6_27
  · exact lpChunk6_6_28
  · exact lpChunk6_6_29
  · exact lpChunk6_6_30
  · exact lpChunk6_6_31
  · exact lpChunk6_6_32
  · exact lpChunk6_6_33
  · exact lpChunk6_6_34
  · exact lpChunk6_6_35
  · exact lpChunk6_6_36
  · exact lpChunk6_6_37
  · exact lpChunk6_6_38
  · exact lpChunk6_6_39
  · exact lpChunk6_6_40
  · exact lpChunk6_6_41
  · exact lpChunk6_6_42
  · exact lpChunk6_6_43
  · exact lpChunk6_6_44
  · exact lpChunk6_6_45
  · exact lpChunk6_6_46
  · exact lpChunk6_6_47
  · exact lpChunk6_6_48
  · exact lpChunk6_6_49
  · exact lpChunk6_6_50
  · exact lpChunk6_6_51
  · exact lpChunk6_6_52
  · exact lpChunk6_6_53
  · exact lpChunk6_6_54
  · exact lpChunk6_6_55
  · exact lpChunk6_6_56
  · exact lpChunk6_6_57
  · exact lpChunk6_6_58
  · exact lpChunk6_6_59
  · exact lpChunk6_6_60
  · exact lpChunk6_6_61
  · exact lpChunk6_6_62
  · exact lpChunk6_6_63
def lpNode6_6 : ShapeUnsat 10 tenOrbitShape6 lpAssume6_6 := .leaf lpCombo6_6
  (lpPass_from_sparse_chunks tenOrbitShape6 (shapeKnown 10 tenOrbitShape6) lpAssume6_6 lpCombo6_6 (fun j => lpChunkClaim6_6[j]!)
    (by decide +kernel) lpAll6_6 (by decide +kernel))

#print axioms lpNode6_6

end UnionClosedBoundary.FiniteMask
