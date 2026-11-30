import CardinalityTenOrbitCert5Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim5_3 : List ℤ := [0, -4, -4, -17, -4, -24, -28, -98, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, -8, -40, -8, -43, -32, -150]
private theorem lpChunk5_3_0 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_1 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 1 = (-4:ℤ) := by decide +kernel
private theorem lpChunk5_3_2 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 2 = (-4:ℤ) := by decide +kernel
private theorem lpChunk5_3_3 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 3 = (-17:ℤ) := by decide +kernel
private theorem lpChunk5_3_4 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk5_3_5 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 5 = (-24:ℤ) := by decide +kernel
private theorem lpChunk5_3_6 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 6 = (-28:ℤ) := by decide +kernel
private theorem lpChunk5_3_7 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 7 = (-98:ℤ) := by decide +kernel
private theorem lpChunk5_3_8 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_9 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_10 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_11 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_12 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_13 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_14 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_15 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_16 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_17 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_18 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_19 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_20 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_21 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_22 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_23 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_24 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_25 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_26 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_27 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_28 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_29 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_30 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_31 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_32 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_33 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_34 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_35 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_36 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_37 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_38 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_39 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_40 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_41 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_42 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_43 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_44 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_45 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_46 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_47 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_48 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_49 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_50 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_51 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_52 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_53 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_54 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_55 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_56 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk5_3_57 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 57 = (-8:ℤ) := by decide +kernel
private theorem lpChunk5_3_58 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 58 = (-8:ℤ) := by decide +kernel
private theorem lpChunk5_3_59 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 59 = (-40:ℤ) := by decide +kernel
private theorem lpChunk5_3_60 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk5_3_61 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 61 = (-43:ℤ) := by decide +kernel
private theorem lpChunk5_3_62 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 62 = (-32:ℤ) := by decide +kernel
private theorem lpChunk5_3_63 : lpSparseChunkValue tenOrbitShape5 lpCombo5_3 63 = (-150:ℤ) := by decide +kernel
private theorem lpAll5_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape5 lpCombo5_3 j.val = lpChunkClaim5_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk5_3_0
  · exact lpChunk5_3_1
  · exact lpChunk5_3_2
  · exact lpChunk5_3_3
  · exact lpChunk5_3_4
  · exact lpChunk5_3_5
  · exact lpChunk5_3_6
  · exact lpChunk5_3_7
  · exact lpChunk5_3_8
  · exact lpChunk5_3_9
  · exact lpChunk5_3_10
  · exact lpChunk5_3_11
  · exact lpChunk5_3_12
  · exact lpChunk5_3_13
  · exact lpChunk5_3_14
  · exact lpChunk5_3_15
  · exact lpChunk5_3_16
  · exact lpChunk5_3_17
  · exact lpChunk5_3_18
  · exact lpChunk5_3_19
  · exact lpChunk5_3_20
  · exact lpChunk5_3_21
  · exact lpChunk5_3_22
  · exact lpChunk5_3_23
  · exact lpChunk5_3_24
  · exact lpChunk5_3_25
  · exact lpChunk5_3_26
  · exact lpChunk5_3_27
  · exact lpChunk5_3_28
  · exact lpChunk5_3_29
  · exact lpChunk5_3_30
  · exact lpChunk5_3_31
  · exact lpChunk5_3_32
  · exact lpChunk5_3_33
  · exact lpChunk5_3_34
  · exact lpChunk5_3_35
  · exact lpChunk5_3_36
  · exact lpChunk5_3_37
  · exact lpChunk5_3_38
  · exact lpChunk5_3_39
  · exact lpChunk5_3_40
  · exact lpChunk5_3_41
  · exact lpChunk5_3_42
  · exact lpChunk5_3_43
  · exact lpChunk5_3_44
  · exact lpChunk5_3_45
  · exact lpChunk5_3_46
  · exact lpChunk5_3_47
  · exact lpChunk5_3_48
  · exact lpChunk5_3_49
  · exact lpChunk5_3_50
  · exact lpChunk5_3_51
  · exact lpChunk5_3_52
  · exact lpChunk5_3_53
  · exact lpChunk5_3_54
  · exact lpChunk5_3_55
  · exact lpChunk5_3_56
  · exact lpChunk5_3_57
  · exact lpChunk5_3_58
  · exact lpChunk5_3_59
  · exact lpChunk5_3_60
  · exact lpChunk5_3_61
  · exact lpChunk5_3_62
  · exact lpChunk5_3_63
def lpNode5_3 : ShapeUnsat 10 tenOrbitShape5 lpAssume5_3 := .leaf lpCombo5_3
  (lpPass_from_sparse_chunks tenOrbitShape5 (shapeKnown 10 tenOrbitShape5) lpAssume5_3 lpCombo5_3 (fun j => lpChunkClaim5_3[j]!)
    (by decide +kernel) lpAll5_3 (by decide +kernel))

#print axioms lpNode5_3

end UnionClosedBoundary.FiniteMask
