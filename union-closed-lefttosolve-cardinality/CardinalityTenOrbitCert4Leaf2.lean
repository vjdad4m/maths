import CardinalityTenOrbitCert4Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim4_2 : List ℤ := [-9, -3, -40, -17, -45, -22, -103, -68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, -16, -23]
private theorem lpChunk4_2_0 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 0 = (-9:ℤ) := by decide +kernel
private theorem lpChunk4_2_1 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 1 = (-3:ℤ) := by decide +kernel
private theorem lpChunk4_2_2 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 2 = (-40:ℤ) := by decide +kernel
private theorem lpChunk4_2_3 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 3 = (-17:ℤ) := by decide +kernel
private theorem lpChunk4_2_4 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 4 = (-45:ℤ) := by decide +kernel
private theorem lpChunk4_2_5 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 5 = (-22:ℤ) := by decide +kernel
private theorem lpChunk4_2_6 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 6 = (-103:ℤ) := by decide +kernel
private theorem lpChunk4_2_7 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 7 = (-68:ℤ) := by decide +kernel
private theorem lpChunk4_2_8 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_9 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_10 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_11 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_12 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_13 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_14 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_15 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_16 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_17 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_18 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_19 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_20 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_21 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_22 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_23 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_24 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_25 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_26 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_27 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_28 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_29 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_30 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_31 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_32 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_33 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_34 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_35 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_36 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_37 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_38 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_39 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_40 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_41 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_42 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_43 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_44 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_45 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_46 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_47 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_48 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_49 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_50 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_51 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_52 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_53 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_54 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_55 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_56 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk4_2_57 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_58 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_59 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_60 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk4_2_61 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 61 = (-2:ℤ) := by decide +kernel
private theorem lpChunk4_2_62 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 62 = (-16:ℤ) := by decide +kernel
private theorem lpChunk4_2_63 : lpSparseChunkValue tenOrbitShape4 lpCombo4_2 63 = (-23:ℤ) := by decide +kernel
private theorem lpAll4_2 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape4 lpCombo4_2 j.val = lpChunkClaim4_2[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk4_2_0
  · exact lpChunk4_2_1
  · exact lpChunk4_2_2
  · exact lpChunk4_2_3
  · exact lpChunk4_2_4
  · exact lpChunk4_2_5
  · exact lpChunk4_2_6
  · exact lpChunk4_2_7
  · exact lpChunk4_2_8
  · exact lpChunk4_2_9
  · exact lpChunk4_2_10
  · exact lpChunk4_2_11
  · exact lpChunk4_2_12
  · exact lpChunk4_2_13
  · exact lpChunk4_2_14
  · exact lpChunk4_2_15
  · exact lpChunk4_2_16
  · exact lpChunk4_2_17
  · exact lpChunk4_2_18
  · exact lpChunk4_2_19
  · exact lpChunk4_2_20
  · exact lpChunk4_2_21
  · exact lpChunk4_2_22
  · exact lpChunk4_2_23
  · exact lpChunk4_2_24
  · exact lpChunk4_2_25
  · exact lpChunk4_2_26
  · exact lpChunk4_2_27
  · exact lpChunk4_2_28
  · exact lpChunk4_2_29
  · exact lpChunk4_2_30
  · exact lpChunk4_2_31
  · exact lpChunk4_2_32
  · exact lpChunk4_2_33
  · exact lpChunk4_2_34
  · exact lpChunk4_2_35
  · exact lpChunk4_2_36
  · exact lpChunk4_2_37
  · exact lpChunk4_2_38
  · exact lpChunk4_2_39
  · exact lpChunk4_2_40
  · exact lpChunk4_2_41
  · exact lpChunk4_2_42
  · exact lpChunk4_2_43
  · exact lpChunk4_2_44
  · exact lpChunk4_2_45
  · exact lpChunk4_2_46
  · exact lpChunk4_2_47
  · exact lpChunk4_2_48
  · exact lpChunk4_2_49
  · exact lpChunk4_2_50
  · exact lpChunk4_2_51
  · exact lpChunk4_2_52
  · exact lpChunk4_2_53
  · exact lpChunk4_2_54
  · exact lpChunk4_2_55
  · exact lpChunk4_2_56
  · exact lpChunk4_2_57
  · exact lpChunk4_2_58
  · exact lpChunk4_2_59
  · exact lpChunk4_2_60
  · exact lpChunk4_2_61
  · exact lpChunk4_2_62
  · exact lpChunk4_2_63
def lpNode4_2 : ShapeUnsat 10 tenOrbitShape4 lpAssume4_2 := .leaf lpCombo4_2
  (lpPass_from_sparse_chunks tenOrbitShape4 (shapeKnown 10 tenOrbitShape4) lpAssume4_2 lpCombo4_2 (fun j => lpChunkClaim4_2[j]!)
    (by decide +kernel) lpAll4_2 (by decide +kernel))

#print axioms lpNode4_2

end UnionClosedBoundary.FiniteMask
