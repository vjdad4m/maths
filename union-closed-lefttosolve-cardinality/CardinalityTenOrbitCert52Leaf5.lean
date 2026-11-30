import CardinalityTenOrbitCert52Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim52_5 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, -1, 0, 0, -4, -11, 0, 0, -4, -10, 0, 0, -29, -12, 0, 0, 0, 0, 0, 0, -4, -11, 0, 0, -4, -11, 0, 0, -28, -13, 0, 0, -7, -23, 0, 0, -41, -44, 0, 0, -40, -52, 0, 0, -80, -29, 0, -43]
private theorem lpChunk52_5_0 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_1 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_2 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_3 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_4 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_5 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_6 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_7 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_8 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_9 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_10 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_11 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_12 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 12 = (-5:ℤ) := by decide +kernel
private theorem lpChunk52_5_13 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_14 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_15 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_16 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_17 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 17 = (-1:ℤ) := by decide +kernel
private theorem lpChunk52_5_18 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_19 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_20 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 20 = (-4:ℤ) := by decide +kernel
private theorem lpChunk52_5_21 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 21 = (-11:ℤ) := by decide +kernel
private theorem lpChunk52_5_22 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_23 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_24 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk52_5_25 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 25 = (-10:ℤ) := by decide +kernel
private theorem lpChunk52_5_26 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_27 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_28 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 28 = (-29:ℤ) := by decide +kernel
private theorem lpChunk52_5_29 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 29 = (-12:ℤ) := by decide +kernel
private theorem lpChunk52_5_30 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_31 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_32 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_33 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_34 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_35 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_36 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 36 = (-4:ℤ) := by decide +kernel
private theorem lpChunk52_5_37 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 37 = (-11:ℤ) := by decide +kernel
private theorem lpChunk52_5_38 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_39 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_40 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk52_5_41 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 41 = (-11:ℤ) := by decide +kernel
private theorem lpChunk52_5_42 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_43 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_44 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 44 = (-28:ℤ) := by decide +kernel
private theorem lpChunk52_5_45 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 45 = (-13:ℤ) := by decide +kernel
private theorem lpChunk52_5_46 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_47 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_48 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 48 = (-7:ℤ) := by decide +kernel
private theorem lpChunk52_5_49 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 49 = (-23:ℤ) := by decide +kernel
private theorem lpChunk52_5_50 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_51 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_52 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 52 = (-41:ℤ) := by decide +kernel
private theorem lpChunk52_5_53 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 53 = (-44:ℤ) := by decide +kernel
private theorem lpChunk52_5_54 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_55 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_56 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 56 = (-40:ℤ) := by decide +kernel
private theorem lpChunk52_5_57 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 57 = (-52:ℤ) := by decide +kernel
private theorem lpChunk52_5_58 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_59 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_60 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 60 = (-80:ℤ) := by decide +kernel
private theorem lpChunk52_5_61 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 61 = (-29:ℤ) := by decide +kernel
private theorem lpChunk52_5_62 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_5_63 : lpSparseChunkValue tenOrbitShape52 lpCombo52_5 63 = (-43:ℤ) := by decide +kernel
private theorem lpAll52_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape52 lpCombo52_5 j.val = lpChunkClaim52_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk52_5_0
  · exact lpChunk52_5_1
  · exact lpChunk52_5_2
  · exact lpChunk52_5_3
  · exact lpChunk52_5_4
  · exact lpChunk52_5_5
  · exact lpChunk52_5_6
  · exact lpChunk52_5_7
  · exact lpChunk52_5_8
  · exact lpChunk52_5_9
  · exact lpChunk52_5_10
  · exact lpChunk52_5_11
  · exact lpChunk52_5_12
  · exact lpChunk52_5_13
  · exact lpChunk52_5_14
  · exact lpChunk52_5_15
  · exact lpChunk52_5_16
  · exact lpChunk52_5_17
  · exact lpChunk52_5_18
  · exact lpChunk52_5_19
  · exact lpChunk52_5_20
  · exact lpChunk52_5_21
  · exact lpChunk52_5_22
  · exact lpChunk52_5_23
  · exact lpChunk52_5_24
  · exact lpChunk52_5_25
  · exact lpChunk52_5_26
  · exact lpChunk52_5_27
  · exact lpChunk52_5_28
  · exact lpChunk52_5_29
  · exact lpChunk52_5_30
  · exact lpChunk52_5_31
  · exact lpChunk52_5_32
  · exact lpChunk52_5_33
  · exact lpChunk52_5_34
  · exact lpChunk52_5_35
  · exact lpChunk52_5_36
  · exact lpChunk52_5_37
  · exact lpChunk52_5_38
  · exact lpChunk52_5_39
  · exact lpChunk52_5_40
  · exact lpChunk52_5_41
  · exact lpChunk52_5_42
  · exact lpChunk52_5_43
  · exact lpChunk52_5_44
  · exact lpChunk52_5_45
  · exact lpChunk52_5_46
  · exact lpChunk52_5_47
  · exact lpChunk52_5_48
  · exact lpChunk52_5_49
  · exact lpChunk52_5_50
  · exact lpChunk52_5_51
  · exact lpChunk52_5_52
  · exact lpChunk52_5_53
  · exact lpChunk52_5_54
  · exact lpChunk52_5_55
  · exact lpChunk52_5_56
  · exact lpChunk52_5_57
  · exact lpChunk52_5_58
  · exact lpChunk52_5_59
  · exact lpChunk52_5_60
  · exact lpChunk52_5_61
  · exact lpChunk52_5_62
  · exact lpChunk52_5_63
def lpNode52_5 : ShapeUnsat 10 tenOrbitShape52 lpAssume52_5 := .leaf lpCombo52_5
  (lpPass_from_sparse_chunks tenOrbitShape52 (shapeKnown 10 tenOrbitShape52) lpAssume52_5 lpCombo52_5 (fun j => lpChunkClaim52_5[j]!)
    (by decide +kernel) lpAll52_5 (by decide +kernel))

#print axioms lpNode52_5

end UnionClosedBoundary.FiniteMask
