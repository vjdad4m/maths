import CardinalityTenOrbitCert118Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim118_4 : List ℤ := [-2, -19, -2, -28, 0, 0, 0, 0, 0, -16, 0, -6, 0, 0, 0, 0, 0, -13, 0, -6, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, -16, -63, -16, -71, 0, 0, 0, 0, -10, -33, -3, -21, 0, 0, 0, 0, -11, -33, -3, -12, 0, 0, 0, 0, -1, -2, 0, 0, -2, -2, 0, 0]
private theorem lpChunk118_4_0 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk118_4_1 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 1 = (-19:ℤ) := by decide +kernel
private theorem lpChunk118_4_2 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk118_4_3 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 3 = (-28:ℤ) := by decide +kernel
private theorem lpChunk118_4_4 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_5 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_6 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_7 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_8 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_9 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 9 = (-16:ℤ) := by decide +kernel
private theorem lpChunk118_4_10 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_11 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 11 = (-6:ℤ) := by decide +kernel
private theorem lpChunk118_4_12 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_13 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_14 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_15 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_16 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_17 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 17 = (-13:ℤ) := by decide +kernel
private theorem lpChunk118_4_18 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_19 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 19 = (-6:ℤ) := by decide +kernel
private theorem lpChunk118_4_20 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_21 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_22 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_23 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_24 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_25 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk118_4_26 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_27 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_28 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_29 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_30 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_31 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_32 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 32 = (-16:ℤ) := by decide +kernel
private theorem lpChunk118_4_33 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 33 = (-63:ℤ) := by decide +kernel
private theorem lpChunk118_4_34 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 34 = (-16:ℤ) := by decide +kernel
private theorem lpChunk118_4_35 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 35 = (-71:ℤ) := by decide +kernel
private theorem lpChunk118_4_36 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_37 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_38 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_39 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_40 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 40 = (-10:ℤ) := by decide +kernel
private theorem lpChunk118_4_41 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 41 = (-33:ℤ) := by decide +kernel
private theorem lpChunk118_4_42 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 42 = (-3:ℤ) := by decide +kernel
private theorem lpChunk118_4_43 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 43 = (-21:ℤ) := by decide +kernel
private theorem lpChunk118_4_44 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_45 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_46 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_47 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_48 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 48 = (-11:ℤ) := by decide +kernel
private theorem lpChunk118_4_49 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 49 = (-33:ℤ) := by decide +kernel
private theorem lpChunk118_4_50 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk118_4_51 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 51 = (-12:ℤ) := by decide +kernel
private theorem lpChunk118_4_52 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_53 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_54 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_55 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_56 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk118_4_57 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 57 = (-2:ℤ) := by decide +kernel
private theorem lpChunk118_4_58 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_59 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_60 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 60 = (-2:ℤ) := by decide +kernel
private theorem lpChunk118_4_61 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 61 = (-2:ℤ) := by decide +kernel
private theorem lpChunk118_4_62 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_4_63 : lpSparseChunkValue tenOrbitShape118 lpCombo118_4 63 = (0:ℤ) := by decide +kernel
private theorem lpAll118_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape118 lpCombo118_4 j.val = lpChunkClaim118_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk118_4_0
  · exact lpChunk118_4_1
  · exact lpChunk118_4_2
  · exact lpChunk118_4_3
  · exact lpChunk118_4_4
  · exact lpChunk118_4_5
  · exact lpChunk118_4_6
  · exact lpChunk118_4_7
  · exact lpChunk118_4_8
  · exact lpChunk118_4_9
  · exact lpChunk118_4_10
  · exact lpChunk118_4_11
  · exact lpChunk118_4_12
  · exact lpChunk118_4_13
  · exact lpChunk118_4_14
  · exact lpChunk118_4_15
  · exact lpChunk118_4_16
  · exact lpChunk118_4_17
  · exact lpChunk118_4_18
  · exact lpChunk118_4_19
  · exact lpChunk118_4_20
  · exact lpChunk118_4_21
  · exact lpChunk118_4_22
  · exact lpChunk118_4_23
  · exact lpChunk118_4_24
  · exact lpChunk118_4_25
  · exact lpChunk118_4_26
  · exact lpChunk118_4_27
  · exact lpChunk118_4_28
  · exact lpChunk118_4_29
  · exact lpChunk118_4_30
  · exact lpChunk118_4_31
  · exact lpChunk118_4_32
  · exact lpChunk118_4_33
  · exact lpChunk118_4_34
  · exact lpChunk118_4_35
  · exact lpChunk118_4_36
  · exact lpChunk118_4_37
  · exact lpChunk118_4_38
  · exact lpChunk118_4_39
  · exact lpChunk118_4_40
  · exact lpChunk118_4_41
  · exact lpChunk118_4_42
  · exact lpChunk118_4_43
  · exact lpChunk118_4_44
  · exact lpChunk118_4_45
  · exact lpChunk118_4_46
  · exact lpChunk118_4_47
  · exact lpChunk118_4_48
  · exact lpChunk118_4_49
  · exact lpChunk118_4_50
  · exact lpChunk118_4_51
  · exact lpChunk118_4_52
  · exact lpChunk118_4_53
  · exact lpChunk118_4_54
  · exact lpChunk118_4_55
  · exact lpChunk118_4_56
  · exact lpChunk118_4_57
  · exact lpChunk118_4_58
  · exact lpChunk118_4_59
  · exact lpChunk118_4_60
  · exact lpChunk118_4_61
  · exact lpChunk118_4_62
  · exact lpChunk118_4_63
def lpNode118_4 : ShapeUnsat 10 tenOrbitShape118 lpAssume118_4 := .leaf lpCombo118_4
  (lpPass_from_sparse_chunks tenOrbitShape118 (shapeKnown 10 tenOrbitShape118) lpAssume118_4 lpCombo118_4 (fun j => lpChunkClaim118_4[j]!)
    (by decide +kernel) lpAll118_4 (by decide +kernel))

#print axioms lpNode118_4

end UnionClosedBoundary.FiniteMask
