import CardinalityTenOrbitCert364Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim364_8 : List ℤ := [0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, -1, 0, -1, -1, -5, 0, 0, 0, -1, 0, -1, -1, -7, 0, -1, -1, -4, 0, -4, -4, -17, 0, 0, 0, -1, 0, -1, -1, -6, 0, 0, 0, -4, 0, -4, -4, -17, 0, 0, -1, -4, -1, -4, -4, -17, 0, -3, -3, -8, -8, -12, -7, -73]
private theorem lpChunk364_8_0 : lpChunkValue tenOrbitShape364 lpCombo364_8 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_1 : lpChunkValue tenOrbitShape364 lpCombo364_8 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_2 : lpChunkValue tenOrbitShape364 lpCombo364_8 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_3 : lpChunkValue tenOrbitShape364 lpCombo364_8 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_4 : lpChunkValue tenOrbitShape364 lpCombo364_8 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_5 : lpChunkValue tenOrbitShape364 lpCombo364_8 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_6 : lpChunkValue tenOrbitShape364 lpCombo364_8 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_7 : lpChunkValue tenOrbitShape364 lpCombo364_8 7 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_8_8 : lpChunkValue tenOrbitShape364 lpCombo364_8 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_9 : lpChunkValue tenOrbitShape364 lpCombo364_8 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_10 : lpChunkValue tenOrbitShape364 lpCombo364_8 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_11 : lpChunkValue tenOrbitShape364 lpCombo364_8 11 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_12 : lpChunkValue tenOrbitShape364 lpCombo364_8 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_13 : lpChunkValue tenOrbitShape364 lpCombo364_8 13 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_14 : lpChunkValue tenOrbitShape364 lpCombo364_8 14 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_15 : lpChunkValue tenOrbitShape364 lpCombo364_8 15 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_8_16 : lpChunkValue tenOrbitShape364 lpCombo364_8 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_17 : lpChunkValue tenOrbitShape364 lpCombo364_8 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_18 : lpChunkValue tenOrbitShape364 lpCombo364_8 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_19 : lpChunkValue tenOrbitShape364 lpCombo364_8 19 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_20 : lpChunkValue tenOrbitShape364 lpCombo364_8 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_21 : lpChunkValue tenOrbitShape364 lpCombo364_8 21 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_22 : lpChunkValue tenOrbitShape364 lpCombo364_8 22 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_23 : lpChunkValue tenOrbitShape364 lpCombo364_8 23 = (-7:ℤ) := by decide +kernel
private theorem lpChunk364_8_24 : lpChunkValue tenOrbitShape364 lpCombo364_8 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_25 : lpChunkValue tenOrbitShape364 lpCombo364_8 25 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_26 : lpChunkValue tenOrbitShape364 lpCombo364_8 26 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_27 : lpChunkValue tenOrbitShape364 lpCombo364_8 27 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_8_28 : lpChunkValue tenOrbitShape364 lpCombo364_8 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_29 : lpChunkValue tenOrbitShape364 lpCombo364_8 29 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_8_30 : lpChunkValue tenOrbitShape364 lpCombo364_8 30 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_8_31 : lpChunkValue tenOrbitShape364 lpCombo364_8 31 = (-17:ℤ) := by decide +kernel
private theorem lpChunk364_8_32 : lpChunkValue tenOrbitShape364 lpCombo364_8 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_33 : lpChunkValue tenOrbitShape364 lpCombo364_8 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_34 : lpChunkValue tenOrbitShape364 lpCombo364_8 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_35 : lpChunkValue tenOrbitShape364 lpCombo364_8 35 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_36 : lpChunkValue tenOrbitShape364 lpCombo364_8 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_37 : lpChunkValue tenOrbitShape364 lpCombo364_8 37 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_38 : lpChunkValue tenOrbitShape364 lpCombo364_8 38 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_39 : lpChunkValue tenOrbitShape364 lpCombo364_8 39 = (-6:ℤ) := by decide +kernel
private theorem lpChunk364_8_40 : lpChunkValue tenOrbitShape364 lpCombo364_8 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_41 : lpChunkValue tenOrbitShape364 lpCombo364_8 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_42 : lpChunkValue tenOrbitShape364 lpCombo364_8 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_43 : lpChunkValue tenOrbitShape364 lpCombo364_8 43 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_8_44 : lpChunkValue tenOrbitShape364 lpCombo364_8 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_45 : lpChunkValue tenOrbitShape364 lpCombo364_8 45 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_8_46 : lpChunkValue tenOrbitShape364 lpCombo364_8 46 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_8_47 : lpChunkValue tenOrbitShape364 lpCombo364_8 47 = (-17:ℤ) := by decide +kernel
private theorem lpChunk364_8_48 : lpChunkValue tenOrbitShape364 lpCombo364_8 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_49 : lpChunkValue tenOrbitShape364 lpCombo364_8 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_50 : lpChunkValue tenOrbitShape364 lpCombo364_8 50 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_51 : lpChunkValue tenOrbitShape364 lpCombo364_8 51 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_8_52 : lpChunkValue tenOrbitShape364 lpCombo364_8 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_8_53 : lpChunkValue tenOrbitShape364 lpCombo364_8 53 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_8_54 : lpChunkValue tenOrbitShape364 lpCombo364_8 54 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_8_55 : lpChunkValue tenOrbitShape364 lpCombo364_8 55 = (-17:ℤ) := by decide +kernel
private theorem lpChunk364_8_56 : lpChunkValue tenOrbitShape364 lpCombo364_8 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_8_57 : lpChunkValue tenOrbitShape364 lpCombo364_8 57 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_8_58 : lpChunkValue tenOrbitShape364 lpCombo364_8 58 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_8_59 : lpChunkValue tenOrbitShape364 lpCombo364_8 59 = (-8:ℤ) := by decide +kernel
private theorem lpChunk364_8_60 : lpChunkValue tenOrbitShape364 lpCombo364_8 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk364_8_61 : lpChunkValue tenOrbitShape364 lpCombo364_8 61 = (-12:ℤ) := by decide +kernel
private theorem lpChunk364_8_62 : lpChunkValue tenOrbitShape364 lpCombo364_8 62 = (-7:ℤ) := by decide +kernel
private theorem lpChunk364_8_63 : lpChunkValue tenOrbitShape364 lpCombo364_8 63 = (-73:ℤ) := by decide +kernel
private theorem lpAll364_8 : ∀ j : Fin 64, lpChunkValue tenOrbitShape364 lpCombo364_8 j.val = lpChunkClaim364_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk364_8_0
  · exact lpChunk364_8_1
  · exact lpChunk364_8_2
  · exact lpChunk364_8_3
  · exact lpChunk364_8_4
  · exact lpChunk364_8_5
  · exact lpChunk364_8_6
  · exact lpChunk364_8_7
  · exact lpChunk364_8_8
  · exact lpChunk364_8_9
  · exact lpChunk364_8_10
  · exact lpChunk364_8_11
  · exact lpChunk364_8_12
  · exact lpChunk364_8_13
  · exact lpChunk364_8_14
  · exact lpChunk364_8_15
  · exact lpChunk364_8_16
  · exact lpChunk364_8_17
  · exact lpChunk364_8_18
  · exact lpChunk364_8_19
  · exact lpChunk364_8_20
  · exact lpChunk364_8_21
  · exact lpChunk364_8_22
  · exact lpChunk364_8_23
  · exact lpChunk364_8_24
  · exact lpChunk364_8_25
  · exact lpChunk364_8_26
  · exact lpChunk364_8_27
  · exact lpChunk364_8_28
  · exact lpChunk364_8_29
  · exact lpChunk364_8_30
  · exact lpChunk364_8_31
  · exact lpChunk364_8_32
  · exact lpChunk364_8_33
  · exact lpChunk364_8_34
  · exact lpChunk364_8_35
  · exact lpChunk364_8_36
  · exact lpChunk364_8_37
  · exact lpChunk364_8_38
  · exact lpChunk364_8_39
  · exact lpChunk364_8_40
  · exact lpChunk364_8_41
  · exact lpChunk364_8_42
  · exact lpChunk364_8_43
  · exact lpChunk364_8_44
  · exact lpChunk364_8_45
  · exact lpChunk364_8_46
  · exact lpChunk364_8_47
  · exact lpChunk364_8_48
  · exact lpChunk364_8_49
  · exact lpChunk364_8_50
  · exact lpChunk364_8_51
  · exact lpChunk364_8_52
  · exact lpChunk364_8_53
  · exact lpChunk364_8_54
  · exact lpChunk364_8_55
  · exact lpChunk364_8_56
  · exact lpChunk364_8_57
  · exact lpChunk364_8_58
  · exact lpChunk364_8_59
  · exact lpChunk364_8_60
  · exact lpChunk364_8_61
  · exact lpChunk364_8_62
  · exact lpChunk364_8_63
def lpNode364_8 : ShapeUnsat 10 tenOrbitShape364 lpAssume364_8 := .leaf lpCombo364_8
  (lpPass_from_chunks tenOrbitShape364 (shapeKnown 10 tenOrbitShape364) lpAssume364_8 lpCombo364_8 (fun j => lpChunkClaim364_8[j]!)
    (by decide +kernel) lpAll364_8 (by decide +kernel))

#print axioms lpNode364_8

end UnionClosedBoundary.FiniteMask
