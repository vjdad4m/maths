import CardinalityTenOrbitCert364Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim364_9 : List ℤ := [0, 0, 0, 0, 0, 0, -2, 0, -2, 0, -5, 0, -6, 0, -4, 0, -2, 0, -6, 0, -5, 0, -6, 0, -12, -2, -8, -2, -8, -3, -3, -2, -1, 0, -5, 0, -5, 0, -7, 0, -12, -2, -17, 0, -17, 0, -9, 0, -12, -2, -16, 0, -15, 0, -13, 0, -27, -8, -13, -5, -13, -5, 0, -6]
private theorem lpChunk364_9_0 : lpChunkValue tenOrbitShape364 lpCombo364_9 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_1 : lpChunkValue tenOrbitShape364 lpCombo364_9 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_2 : lpChunkValue tenOrbitShape364 lpCombo364_9 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_3 : lpChunkValue tenOrbitShape364 lpCombo364_9 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_4 : lpChunkValue tenOrbitShape364 lpCombo364_9 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_5 : lpChunkValue tenOrbitShape364 lpCombo364_9 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_6 : lpChunkValue tenOrbitShape364 lpCombo364_9 6 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_9_7 : lpChunkValue tenOrbitShape364 lpCombo364_9 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_8 : lpChunkValue tenOrbitShape364 lpCombo364_9 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_9_9 : lpChunkValue tenOrbitShape364 lpCombo364_9 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_10 : lpChunkValue tenOrbitShape364 lpCombo364_9 10 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_9_11 : lpChunkValue tenOrbitShape364 lpCombo364_9 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_12 : lpChunkValue tenOrbitShape364 lpCombo364_9 12 = (-6:ℤ) := by decide +kernel
private theorem lpChunk364_9_13 : lpChunkValue tenOrbitShape364 lpCombo364_9 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_14 : lpChunkValue tenOrbitShape364 lpCombo364_9 14 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_9_15 : lpChunkValue tenOrbitShape364 lpCombo364_9 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_16 : lpChunkValue tenOrbitShape364 lpCombo364_9 16 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_9_17 : lpChunkValue tenOrbitShape364 lpCombo364_9 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_18 : lpChunkValue tenOrbitShape364 lpCombo364_9 18 = (-6:ℤ) := by decide +kernel
private theorem lpChunk364_9_19 : lpChunkValue tenOrbitShape364 lpCombo364_9 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_20 : lpChunkValue tenOrbitShape364 lpCombo364_9 20 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_9_21 : lpChunkValue tenOrbitShape364 lpCombo364_9 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_22 : lpChunkValue tenOrbitShape364 lpCombo364_9 22 = (-6:ℤ) := by decide +kernel
private theorem lpChunk364_9_23 : lpChunkValue tenOrbitShape364 lpCombo364_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_24 : lpChunkValue tenOrbitShape364 lpCombo364_9 24 = (-12:ℤ) := by decide +kernel
private theorem lpChunk364_9_25 : lpChunkValue tenOrbitShape364 lpCombo364_9 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_9_26 : lpChunkValue tenOrbitShape364 lpCombo364_9 26 = (-8:ℤ) := by decide +kernel
private theorem lpChunk364_9_27 : lpChunkValue tenOrbitShape364 lpCombo364_9 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_9_28 : lpChunkValue tenOrbitShape364 lpCombo364_9 28 = (-8:ℤ) := by decide +kernel
private theorem lpChunk364_9_29 : lpChunkValue tenOrbitShape364 lpCombo364_9 29 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_9_30 : lpChunkValue tenOrbitShape364 lpCombo364_9 30 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_9_31 : lpChunkValue tenOrbitShape364 lpCombo364_9 31 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_9_32 : lpChunkValue tenOrbitShape364 lpCombo364_9 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_9_33 : lpChunkValue tenOrbitShape364 lpCombo364_9 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_34 : lpChunkValue tenOrbitShape364 lpCombo364_9 34 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_9_35 : lpChunkValue tenOrbitShape364 lpCombo364_9 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_36 : lpChunkValue tenOrbitShape364 lpCombo364_9 36 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_9_37 : lpChunkValue tenOrbitShape364 lpCombo364_9 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_38 : lpChunkValue tenOrbitShape364 lpCombo364_9 38 = (-7:ℤ) := by decide +kernel
private theorem lpChunk364_9_39 : lpChunkValue tenOrbitShape364 lpCombo364_9 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_40 : lpChunkValue tenOrbitShape364 lpCombo364_9 40 = (-12:ℤ) := by decide +kernel
private theorem lpChunk364_9_41 : lpChunkValue tenOrbitShape364 lpCombo364_9 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_9_42 : lpChunkValue tenOrbitShape364 lpCombo364_9 42 = (-17:ℤ) := by decide +kernel
private theorem lpChunk364_9_43 : lpChunkValue tenOrbitShape364 lpCombo364_9 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_44 : lpChunkValue tenOrbitShape364 lpCombo364_9 44 = (-17:ℤ) := by decide +kernel
private theorem lpChunk364_9_45 : lpChunkValue tenOrbitShape364 lpCombo364_9 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_46 : lpChunkValue tenOrbitShape364 lpCombo364_9 46 = (-9:ℤ) := by decide +kernel
private theorem lpChunk364_9_47 : lpChunkValue tenOrbitShape364 lpCombo364_9 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_48 : lpChunkValue tenOrbitShape364 lpCombo364_9 48 = (-12:ℤ) := by decide +kernel
private theorem lpChunk364_9_49 : lpChunkValue tenOrbitShape364 lpCombo364_9 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_9_50 : lpChunkValue tenOrbitShape364 lpCombo364_9 50 = (-16:ℤ) := by decide +kernel
private theorem lpChunk364_9_51 : lpChunkValue tenOrbitShape364 lpCombo364_9 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_52 : lpChunkValue tenOrbitShape364 lpCombo364_9 52 = (-15:ℤ) := by decide +kernel
private theorem lpChunk364_9_53 : lpChunkValue tenOrbitShape364 lpCombo364_9 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_54 : lpChunkValue tenOrbitShape364 lpCombo364_9 54 = (-13:ℤ) := by decide +kernel
private theorem lpChunk364_9_55 : lpChunkValue tenOrbitShape364 lpCombo364_9 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_56 : lpChunkValue tenOrbitShape364 lpCombo364_9 56 = (-27:ℤ) := by decide +kernel
private theorem lpChunk364_9_57 : lpChunkValue tenOrbitShape364 lpCombo364_9 57 = (-8:ℤ) := by decide +kernel
private theorem lpChunk364_9_58 : lpChunkValue tenOrbitShape364 lpCombo364_9 58 = (-13:ℤ) := by decide +kernel
private theorem lpChunk364_9_59 : lpChunkValue tenOrbitShape364 lpCombo364_9 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_9_60 : lpChunkValue tenOrbitShape364 lpCombo364_9 60 = (-13:ℤ) := by decide +kernel
private theorem lpChunk364_9_61 : lpChunkValue tenOrbitShape364 lpCombo364_9 61 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_9_62 : lpChunkValue tenOrbitShape364 lpCombo364_9 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_9_63 : lpChunkValue tenOrbitShape364 lpCombo364_9 63 = (-6:ℤ) := by decide +kernel
private theorem lpAll364_9 : ∀ j : Fin 64, lpChunkValue tenOrbitShape364 lpCombo364_9 j.val = lpChunkClaim364_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk364_9_0
  · exact lpChunk364_9_1
  · exact lpChunk364_9_2
  · exact lpChunk364_9_3
  · exact lpChunk364_9_4
  · exact lpChunk364_9_5
  · exact lpChunk364_9_6
  · exact lpChunk364_9_7
  · exact lpChunk364_9_8
  · exact lpChunk364_9_9
  · exact lpChunk364_9_10
  · exact lpChunk364_9_11
  · exact lpChunk364_9_12
  · exact lpChunk364_9_13
  · exact lpChunk364_9_14
  · exact lpChunk364_9_15
  · exact lpChunk364_9_16
  · exact lpChunk364_9_17
  · exact lpChunk364_9_18
  · exact lpChunk364_9_19
  · exact lpChunk364_9_20
  · exact lpChunk364_9_21
  · exact lpChunk364_9_22
  · exact lpChunk364_9_23
  · exact lpChunk364_9_24
  · exact lpChunk364_9_25
  · exact lpChunk364_9_26
  · exact lpChunk364_9_27
  · exact lpChunk364_9_28
  · exact lpChunk364_9_29
  · exact lpChunk364_9_30
  · exact lpChunk364_9_31
  · exact lpChunk364_9_32
  · exact lpChunk364_9_33
  · exact lpChunk364_9_34
  · exact lpChunk364_9_35
  · exact lpChunk364_9_36
  · exact lpChunk364_9_37
  · exact lpChunk364_9_38
  · exact lpChunk364_9_39
  · exact lpChunk364_9_40
  · exact lpChunk364_9_41
  · exact lpChunk364_9_42
  · exact lpChunk364_9_43
  · exact lpChunk364_9_44
  · exact lpChunk364_9_45
  · exact lpChunk364_9_46
  · exact lpChunk364_9_47
  · exact lpChunk364_9_48
  · exact lpChunk364_9_49
  · exact lpChunk364_9_50
  · exact lpChunk364_9_51
  · exact lpChunk364_9_52
  · exact lpChunk364_9_53
  · exact lpChunk364_9_54
  · exact lpChunk364_9_55
  · exact lpChunk364_9_56
  · exact lpChunk364_9_57
  · exact lpChunk364_9_58
  · exact lpChunk364_9_59
  · exact lpChunk364_9_60
  · exact lpChunk364_9_61
  · exact lpChunk364_9_62
  · exact lpChunk364_9_63
def lpNode364_9 : ShapeUnsat 10 tenOrbitShape364 lpAssume364_9 := .leaf lpCombo364_9
  (lpPass_from_chunks tenOrbitShape364 (shapeKnown 10 tenOrbitShape364) lpAssume364_9 lpCombo364_9 (fun j => lpChunkClaim364_9[j]!)
    (by decide +kernel) lpAll364_9 (by decide +kernel))

#print axioms lpNode364_9

end UnionClosedBoundary.FiniteMask
