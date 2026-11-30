import CardinalityTenOrbitCert20Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim20_2 : List ℤ := [-7, -6, 0, 0, 0, 0, 0, 0, -45, -20, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, -19, 0, 0, 0, 0, 0, 0, 0, -39, -15, 0, 0, 0, 0, 0, 0, -68, -18, 0, 0, 0, 0, 0, 0, -21, -3, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -11, -9]
private theorem lpChunk20_2_0 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 0 = (-7:ℤ) := by decide +kernel
private theorem lpChunk20_2_1 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 1 = (-6:ℤ) := by decide +kernel
private theorem lpChunk20_2_2 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_3 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_4 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_5 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_6 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_7 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_8 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 8 = (-45:ℤ) := by decide +kernel
private theorem lpChunk20_2_9 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 9 = (-20:ℤ) := by decide +kernel
private theorem lpChunk20_2_10 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_11 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_12 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_13 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_14 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_15 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_16 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 16 = (-6:ℤ) := by decide +kernel
private theorem lpChunk20_2_17 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_18 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_19 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_20 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_21 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_22 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_23 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_24 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 24 = (-19:ℤ) := by decide +kernel
private theorem lpChunk20_2_25 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_26 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_27 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_28 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_29 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_30 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_31 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_32 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 32 = (-39:ℤ) := by decide +kernel
private theorem lpChunk20_2_33 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 33 = (-15:ℤ) := by decide +kernel
private theorem lpChunk20_2_34 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_35 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_36 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_37 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_38 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_39 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_40 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 40 = (-68:ℤ) := by decide +kernel
private theorem lpChunk20_2_41 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 41 = (-18:ℤ) := by decide +kernel
private theorem lpChunk20_2_42 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_43 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_44 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_45 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_46 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_47 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_48 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 48 = (-21:ℤ) := by decide +kernel
private theorem lpChunk20_2_49 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk20_2_50 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_51 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_52 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_53 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_54 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_55 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_56 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk20_2_57 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_58 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_59 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_60 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_61 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk20_2_62 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 62 = (-11:ℤ) := by decide +kernel
private theorem lpChunk20_2_63 : lpSparseChunkValue tenOrbitShape20 lpCombo20_2 63 = (-9:ℤ) := by decide +kernel
private theorem lpAll20_2 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape20 lpCombo20_2 j.val = lpChunkClaim20_2[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk20_2_0
  · exact lpChunk20_2_1
  · exact lpChunk20_2_2
  · exact lpChunk20_2_3
  · exact lpChunk20_2_4
  · exact lpChunk20_2_5
  · exact lpChunk20_2_6
  · exact lpChunk20_2_7
  · exact lpChunk20_2_8
  · exact lpChunk20_2_9
  · exact lpChunk20_2_10
  · exact lpChunk20_2_11
  · exact lpChunk20_2_12
  · exact lpChunk20_2_13
  · exact lpChunk20_2_14
  · exact lpChunk20_2_15
  · exact lpChunk20_2_16
  · exact lpChunk20_2_17
  · exact lpChunk20_2_18
  · exact lpChunk20_2_19
  · exact lpChunk20_2_20
  · exact lpChunk20_2_21
  · exact lpChunk20_2_22
  · exact lpChunk20_2_23
  · exact lpChunk20_2_24
  · exact lpChunk20_2_25
  · exact lpChunk20_2_26
  · exact lpChunk20_2_27
  · exact lpChunk20_2_28
  · exact lpChunk20_2_29
  · exact lpChunk20_2_30
  · exact lpChunk20_2_31
  · exact lpChunk20_2_32
  · exact lpChunk20_2_33
  · exact lpChunk20_2_34
  · exact lpChunk20_2_35
  · exact lpChunk20_2_36
  · exact lpChunk20_2_37
  · exact lpChunk20_2_38
  · exact lpChunk20_2_39
  · exact lpChunk20_2_40
  · exact lpChunk20_2_41
  · exact lpChunk20_2_42
  · exact lpChunk20_2_43
  · exact lpChunk20_2_44
  · exact lpChunk20_2_45
  · exact lpChunk20_2_46
  · exact lpChunk20_2_47
  · exact lpChunk20_2_48
  · exact lpChunk20_2_49
  · exact lpChunk20_2_50
  · exact lpChunk20_2_51
  · exact lpChunk20_2_52
  · exact lpChunk20_2_53
  · exact lpChunk20_2_54
  · exact lpChunk20_2_55
  · exact lpChunk20_2_56
  · exact lpChunk20_2_57
  · exact lpChunk20_2_58
  · exact lpChunk20_2_59
  · exact lpChunk20_2_60
  · exact lpChunk20_2_61
  · exact lpChunk20_2_62
  · exact lpChunk20_2_63
def lpNode20_2 : ShapeUnsat 10 tenOrbitShape20 lpAssume20_2 := .leaf lpCombo20_2
  (lpPass_from_sparse_chunks tenOrbitShape20 (shapeKnown 10 tenOrbitShape20) lpAssume20_2 lpCombo20_2 (fun j => lpChunkClaim20_2[j]!)
    (by decide +kernel) lpAll20_2 (by decide +kernel))

#print axioms lpNode20_2

end UnionClosedBoundary.FiniteMask
