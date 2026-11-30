import CardinalityTenOrbitCert322Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim322_4 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -22, -13, -13, -2, -14, -2, -2, 0, -1, 0, 0, 0, 0, 0, 0, 0, -22, -13, -13, -2, -13, -2, -2, 0, -22, -13, -13, -2, -13, -2, -2, 0, -60, -37, -38, -8, -48, -8, -13, -22]
private theorem lpChunk322_4_0 : lpChunkValue tenOrbitShape322 lpCombo322_4 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_1 : lpChunkValue tenOrbitShape322 lpCombo322_4 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_2 : lpChunkValue tenOrbitShape322 lpCombo322_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_3 : lpChunkValue tenOrbitShape322 lpCombo322_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_4 : lpChunkValue tenOrbitShape322 lpCombo322_4 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_5 : lpChunkValue tenOrbitShape322 lpCombo322_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_6 : lpChunkValue tenOrbitShape322 lpCombo322_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_7 : lpChunkValue tenOrbitShape322 lpCombo322_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_8 : lpChunkValue tenOrbitShape322 lpCombo322_4 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_9 : lpChunkValue tenOrbitShape322 lpCombo322_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_10 : lpChunkValue tenOrbitShape322 lpCombo322_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_11 : lpChunkValue tenOrbitShape322 lpCombo322_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_12 : lpChunkValue tenOrbitShape322 lpCombo322_4 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_13 : lpChunkValue tenOrbitShape322 lpCombo322_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_14 : lpChunkValue tenOrbitShape322 lpCombo322_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_15 : lpChunkValue tenOrbitShape322 lpCombo322_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_16 : lpChunkValue tenOrbitShape322 lpCombo322_4 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk322_4_17 : lpChunkValue tenOrbitShape322 lpCombo322_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_18 : lpChunkValue tenOrbitShape322 lpCombo322_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_19 : lpChunkValue tenOrbitShape322 lpCombo322_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_20 : lpChunkValue tenOrbitShape322 lpCombo322_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_21 : lpChunkValue tenOrbitShape322 lpCombo322_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_22 : lpChunkValue tenOrbitShape322 lpCombo322_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_23 : lpChunkValue tenOrbitShape322 lpCombo322_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_24 : lpChunkValue tenOrbitShape322 lpCombo322_4 24 = (-22:ℤ) := by decide +kernel
private theorem lpChunk322_4_25 : lpChunkValue tenOrbitShape322 lpCombo322_4 25 = (-13:ℤ) := by decide +kernel
private theorem lpChunk322_4_26 : lpChunkValue tenOrbitShape322 lpCombo322_4 26 = (-13:ℤ) := by decide +kernel
private theorem lpChunk322_4_27 : lpChunkValue tenOrbitShape322 lpCombo322_4 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_4_28 : lpChunkValue tenOrbitShape322 lpCombo322_4 28 = (-14:ℤ) := by decide +kernel
private theorem lpChunk322_4_29 : lpChunkValue tenOrbitShape322 lpCombo322_4 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_4_30 : lpChunkValue tenOrbitShape322 lpCombo322_4 30 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_4_31 : lpChunkValue tenOrbitShape322 lpCombo322_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_32 : lpChunkValue tenOrbitShape322 lpCombo322_4 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk322_4_33 : lpChunkValue tenOrbitShape322 lpCombo322_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_34 : lpChunkValue tenOrbitShape322 lpCombo322_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_35 : lpChunkValue tenOrbitShape322 lpCombo322_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_36 : lpChunkValue tenOrbitShape322 lpCombo322_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_37 : lpChunkValue tenOrbitShape322 lpCombo322_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_38 : lpChunkValue tenOrbitShape322 lpCombo322_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_39 : lpChunkValue tenOrbitShape322 lpCombo322_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_40 : lpChunkValue tenOrbitShape322 lpCombo322_4 40 = (-22:ℤ) := by decide +kernel
private theorem lpChunk322_4_41 : lpChunkValue tenOrbitShape322 lpCombo322_4 41 = (-13:ℤ) := by decide +kernel
private theorem lpChunk322_4_42 : lpChunkValue tenOrbitShape322 lpCombo322_4 42 = (-13:ℤ) := by decide +kernel
private theorem lpChunk322_4_43 : lpChunkValue tenOrbitShape322 lpCombo322_4 43 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_4_44 : lpChunkValue tenOrbitShape322 lpCombo322_4 44 = (-13:ℤ) := by decide +kernel
private theorem lpChunk322_4_45 : lpChunkValue tenOrbitShape322 lpCombo322_4 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_4_46 : lpChunkValue tenOrbitShape322 lpCombo322_4 46 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_4_47 : lpChunkValue tenOrbitShape322 lpCombo322_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_48 : lpChunkValue tenOrbitShape322 lpCombo322_4 48 = (-22:ℤ) := by decide +kernel
private theorem lpChunk322_4_49 : lpChunkValue tenOrbitShape322 lpCombo322_4 49 = (-13:ℤ) := by decide +kernel
private theorem lpChunk322_4_50 : lpChunkValue tenOrbitShape322 lpCombo322_4 50 = (-13:ℤ) := by decide +kernel
private theorem lpChunk322_4_51 : lpChunkValue tenOrbitShape322 lpCombo322_4 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_4_52 : lpChunkValue tenOrbitShape322 lpCombo322_4 52 = (-13:ℤ) := by decide +kernel
private theorem lpChunk322_4_53 : lpChunkValue tenOrbitShape322 lpCombo322_4 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_4_54 : lpChunkValue tenOrbitShape322 lpCombo322_4 54 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_4_55 : lpChunkValue tenOrbitShape322 lpCombo322_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_4_56 : lpChunkValue tenOrbitShape322 lpCombo322_4 56 = (-60:ℤ) := by decide +kernel
private theorem lpChunk322_4_57 : lpChunkValue tenOrbitShape322 lpCombo322_4 57 = (-37:ℤ) := by decide +kernel
private theorem lpChunk322_4_58 : lpChunkValue tenOrbitShape322 lpCombo322_4 58 = (-38:ℤ) := by decide +kernel
private theorem lpChunk322_4_59 : lpChunkValue tenOrbitShape322 lpCombo322_4 59 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_4_60 : lpChunkValue tenOrbitShape322 lpCombo322_4 60 = (-48:ℤ) := by decide +kernel
private theorem lpChunk322_4_61 : lpChunkValue tenOrbitShape322 lpCombo322_4 61 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_4_62 : lpChunkValue tenOrbitShape322 lpCombo322_4 62 = (-13:ℤ) := by decide +kernel
private theorem lpChunk322_4_63 : lpChunkValue tenOrbitShape322 lpCombo322_4 63 = (-22:ℤ) := by decide +kernel
private theorem lpAll322_4 : ∀ j : Fin 64, lpChunkValue tenOrbitShape322 lpCombo322_4 j.val = lpChunkClaim322_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk322_4_0
  · exact lpChunk322_4_1
  · exact lpChunk322_4_2
  · exact lpChunk322_4_3
  · exact lpChunk322_4_4
  · exact lpChunk322_4_5
  · exact lpChunk322_4_6
  · exact lpChunk322_4_7
  · exact lpChunk322_4_8
  · exact lpChunk322_4_9
  · exact lpChunk322_4_10
  · exact lpChunk322_4_11
  · exact lpChunk322_4_12
  · exact lpChunk322_4_13
  · exact lpChunk322_4_14
  · exact lpChunk322_4_15
  · exact lpChunk322_4_16
  · exact lpChunk322_4_17
  · exact lpChunk322_4_18
  · exact lpChunk322_4_19
  · exact lpChunk322_4_20
  · exact lpChunk322_4_21
  · exact lpChunk322_4_22
  · exact lpChunk322_4_23
  · exact lpChunk322_4_24
  · exact lpChunk322_4_25
  · exact lpChunk322_4_26
  · exact lpChunk322_4_27
  · exact lpChunk322_4_28
  · exact lpChunk322_4_29
  · exact lpChunk322_4_30
  · exact lpChunk322_4_31
  · exact lpChunk322_4_32
  · exact lpChunk322_4_33
  · exact lpChunk322_4_34
  · exact lpChunk322_4_35
  · exact lpChunk322_4_36
  · exact lpChunk322_4_37
  · exact lpChunk322_4_38
  · exact lpChunk322_4_39
  · exact lpChunk322_4_40
  · exact lpChunk322_4_41
  · exact lpChunk322_4_42
  · exact lpChunk322_4_43
  · exact lpChunk322_4_44
  · exact lpChunk322_4_45
  · exact lpChunk322_4_46
  · exact lpChunk322_4_47
  · exact lpChunk322_4_48
  · exact lpChunk322_4_49
  · exact lpChunk322_4_50
  · exact lpChunk322_4_51
  · exact lpChunk322_4_52
  · exact lpChunk322_4_53
  · exact lpChunk322_4_54
  · exact lpChunk322_4_55
  · exact lpChunk322_4_56
  · exact lpChunk322_4_57
  · exact lpChunk322_4_58
  · exact lpChunk322_4_59
  · exact lpChunk322_4_60
  · exact lpChunk322_4_61
  · exact lpChunk322_4_62
  · exact lpChunk322_4_63
def lpNode322_4 : ShapeUnsat 10 tenOrbitShape322 lpAssume322_4 := .leaf lpCombo322_4
  (lpPass_from_chunks tenOrbitShape322 (shapeKnown 10 tenOrbitShape322) lpAssume322_4 lpCombo322_4 (fun j => lpChunkClaim322_4[j]!)
    (by decide +kernel) lpAll322_4 (by decide +kernel))

#print axioms lpNode322_4

end UnionClosedBoundary.FiniteMask
