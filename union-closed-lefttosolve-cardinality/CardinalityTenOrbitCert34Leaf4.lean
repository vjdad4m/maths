import CardinalityTenOrbitCert34Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim34_4 : List ℤ := [-22, 0, -27, 0, -29, 0, -18, 0, -19, 0, -12, 0, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -69, 0, -49, 0, -39, 0, -2, 0, -24, 0, -8, 0, -8, 0, 0, 0]
private theorem lpChunk34_4_0 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 0 = (-22:ℤ) := by decide +kernel
private theorem lpChunk34_4_1 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_2 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 2 = (-27:ℤ) := by decide +kernel
private theorem lpChunk34_4_3 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_4 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 4 = (-29:ℤ) := by decide +kernel
private theorem lpChunk34_4_5 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_6 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 6 = (-18:ℤ) := by decide +kernel
private theorem lpChunk34_4_7 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_8 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 8 = (-19:ℤ) := by decide +kernel
private theorem lpChunk34_4_9 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_10 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 10 = (-12:ℤ) := by decide +kernel
private theorem lpChunk34_4_11 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_12 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 12 = (-10:ℤ) := by decide +kernel
private theorem lpChunk34_4_13 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_14 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_15 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_16 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_17 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_18 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_19 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_20 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_21 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_22 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_23 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_24 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_25 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_26 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_27 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_28 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_29 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_30 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_31 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_32 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_33 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_34 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_35 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_36 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_37 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_38 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_39 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_40 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_41 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_42 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_43 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_44 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_45 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_46 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_47 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_48 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 48 = (-69:ℤ) := by decide +kernel
private theorem lpChunk34_4_49 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_50 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 50 = (-49:ℤ) := by decide +kernel
private theorem lpChunk34_4_51 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_52 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 52 = (-39:ℤ) := by decide +kernel
private theorem lpChunk34_4_53 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_54 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 54 = (-2:ℤ) := by decide +kernel
private theorem lpChunk34_4_55 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_56 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 56 = (-24:ℤ) := by decide +kernel
private theorem lpChunk34_4_57 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_58 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 58 = (-8:ℤ) := by decide +kernel
private theorem lpChunk34_4_59 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_60 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk34_4_61 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_62 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_4_63 : lpSparseChunkValue tenOrbitShape34 lpCombo34_4 63 = (0:ℤ) := by decide +kernel
private theorem lpAll34_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape34 lpCombo34_4 j.val = lpChunkClaim34_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk34_4_0
  · exact lpChunk34_4_1
  · exact lpChunk34_4_2
  · exact lpChunk34_4_3
  · exact lpChunk34_4_4
  · exact lpChunk34_4_5
  · exact lpChunk34_4_6
  · exact lpChunk34_4_7
  · exact lpChunk34_4_8
  · exact lpChunk34_4_9
  · exact lpChunk34_4_10
  · exact lpChunk34_4_11
  · exact lpChunk34_4_12
  · exact lpChunk34_4_13
  · exact lpChunk34_4_14
  · exact lpChunk34_4_15
  · exact lpChunk34_4_16
  · exact lpChunk34_4_17
  · exact lpChunk34_4_18
  · exact lpChunk34_4_19
  · exact lpChunk34_4_20
  · exact lpChunk34_4_21
  · exact lpChunk34_4_22
  · exact lpChunk34_4_23
  · exact lpChunk34_4_24
  · exact lpChunk34_4_25
  · exact lpChunk34_4_26
  · exact lpChunk34_4_27
  · exact lpChunk34_4_28
  · exact lpChunk34_4_29
  · exact lpChunk34_4_30
  · exact lpChunk34_4_31
  · exact lpChunk34_4_32
  · exact lpChunk34_4_33
  · exact lpChunk34_4_34
  · exact lpChunk34_4_35
  · exact lpChunk34_4_36
  · exact lpChunk34_4_37
  · exact lpChunk34_4_38
  · exact lpChunk34_4_39
  · exact lpChunk34_4_40
  · exact lpChunk34_4_41
  · exact lpChunk34_4_42
  · exact lpChunk34_4_43
  · exact lpChunk34_4_44
  · exact lpChunk34_4_45
  · exact lpChunk34_4_46
  · exact lpChunk34_4_47
  · exact lpChunk34_4_48
  · exact lpChunk34_4_49
  · exact lpChunk34_4_50
  · exact lpChunk34_4_51
  · exact lpChunk34_4_52
  · exact lpChunk34_4_53
  · exact lpChunk34_4_54
  · exact lpChunk34_4_55
  · exact lpChunk34_4_56
  · exact lpChunk34_4_57
  · exact lpChunk34_4_58
  · exact lpChunk34_4_59
  · exact lpChunk34_4_60
  · exact lpChunk34_4_61
  · exact lpChunk34_4_62
  · exact lpChunk34_4_63
def lpNode34_4 : ShapeUnsat 10 tenOrbitShape34 lpAssume34_4 := .leaf lpCombo34_4
  (lpPass_from_sparse_chunks tenOrbitShape34 (shapeKnown 10 tenOrbitShape34) lpAssume34_4 lpCombo34_4 (fun j => lpChunkClaim34_4[j]!)
    (by decide +kernel) lpAll34_4 (by decide +kernel))

#print axioms lpNode34_4

end UnionClosedBoundary.FiniteMask
