import CardinalityTenOrbitCert34Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim34_5 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, -23, -15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, -18, 0, -5, 0, -20, 0, -58, 0, -44, -58]
private theorem lpChunk34_5_0 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_1 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_2 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_3 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_4 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_5 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_6 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_7 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_8 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_9 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_10 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_11 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_12 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 12 = (-5:ℤ) := by decide +kernel
private theorem lpChunk34_5_13 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_14 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 14 = (-23:ℤ) := by decide +kernel
private theorem lpChunk34_5_15 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 15 = (-15:ℤ) := by decide +kernel
private theorem lpChunk34_5_16 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_17 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_18 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_19 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_20 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_21 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_22 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_23 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_24 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_25 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_26 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_27 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_28 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_29 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_30 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_31 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_32 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_33 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_34 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_35 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_36 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_37 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_38 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_39 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_40 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_41 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_42 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_43 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_44 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_45 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_46 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_47 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_48 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_49 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_50 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_51 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_52 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 52 = (-6:ℤ) := by decide +kernel
private theorem lpChunk34_5_53 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_54 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 54 = (-18:ℤ) := by decide +kernel
private theorem lpChunk34_5_55 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_56 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 56 = (-5:ℤ) := by decide +kernel
private theorem lpChunk34_5_57 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_58 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 58 = (-20:ℤ) := by decide +kernel
private theorem lpChunk34_5_59 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_60 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 60 = (-58:ℤ) := by decide +kernel
private theorem lpChunk34_5_61 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_5_62 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 62 = (-44:ℤ) := by decide +kernel
private theorem lpChunk34_5_63 : lpSparseChunkValue tenOrbitShape34 lpCombo34_5 63 = (-58:ℤ) := by decide +kernel
private theorem lpAll34_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape34 lpCombo34_5 j.val = lpChunkClaim34_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk34_5_0
  · exact lpChunk34_5_1
  · exact lpChunk34_5_2
  · exact lpChunk34_5_3
  · exact lpChunk34_5_4
  · exact lpChunk34_5_5
  · exact lpChunk34_5_6
  · exact lpChunk34_5_7
  · exact lpChunk34_5_8
  · exact lpChunk34_5_9
  · exact lpChunk34_5_10
  · exact lpChunk34_5_11
  · exact lpChunk34_5_12
  · exact lpChunk34_5_13
  · exact lpChunk34_5_14
  · exact lpChunk34_5_15
  · exact lpChunk34_5_16
  · exact lpChunk34_5_17
  · exact lpChunk34_5_18
  · exact lpChunk34_5_19
  · exact lpChunk34_5_20
  · exact lpChunk34_5_21
  · exact lpChunk34_5_22
  · exact lpChunk34_5_23
  · exact lpChunk34_5_24
  · exact lpChunk34_5_25
  · exact lpChunk34_5_26
  · exact lpChunk34_5_27
  · exact lpChunk34_5_28
  · exact lpChunk34_5_29
  · exact lpChunk34_5_30
  · exact lpChunk34_5_31
  · exact lpChunk34_5_32
  · exact lpChunk34_5_33
  · exact lpChunk34_5_34
  · exact lpChunk34_5_35
  · exact lpChunk34_5_36
  · exact lpChunk34_5_37
  · exact lpChunk34_5_38
  · exact lpChunk34_5_39
  · exact lpChunk34_5_40
  · exact lpChunk34_5_41
  · exact lpChunk34_5_42
  · exact lpChunk34_5_43
  · exact lpChunk34_5_44
  · exact lpChunk34_5_45
  · exact lpChunk34_5_46
  · exact lpChunk34_5_47
  · exact lpChunk34_5_48
  · exact lpChunk34_5_49
  · exact lpChunk34_5_50
  · exact lpChunk34_5_51
  · exact lpChunk34_5_52
  · exact lpChunk34_5_53
  · exact lpChunk34_5_54
  · exact lpChunk34_5_55
  · exact lpChunk34_5_56
  · exact lpChunk34_5_57
  · exact lpChunk34_5_58
  · exact lpChunk34_5_59
  · exact lpChunk34_5_60
  · exact lpChunk34_5_61
  · exact lpChunk34_5_62
  · exact lpChunk34_5_63
def lpNode34_5 : ShapeUnsat 10 tenOrbitShape34 lpAssume34_5 := .leaf lpCombo34_5
  (lpPass_from_sparse_chunks tenOrbitShape34 (shapeKnown 10 tenOrbitShape34) lpAssume34_5 lpCombo34_5 (fun j => lpChunkClaim34_5[j]!)
    (by decide +kernel) lpAll34_5 (by decide +kernel))

#print axioms lpNode34_5

end UnionClosedBoundary.FiniteMask
