import CardinalityTenOrbitCert364Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim364_6 : List ℤ := [0, 0, 0, -4, 0, -2, 0, -3, 0, -3, 0, -3, 0, -4, 0, -4, 0, -2, 0, -3, 0, -4, 0, -2, 0, -3, 0, -5, 0, -5, 0, -1, 0, -1, -1, -3, 0, -4, 0, -4, 0, -4, 0, -4, 0, -5, 0, -1, 0, -4, 0, -2, 0, -5, 0, -1, 0, -5, 0, -1, 0, -7, 0, -6]
private theorem lpChunk364_6_0 : lpChunkValue tenOrbitShape364 lpCombo364_6 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_1 : lpChunkValue tenOrbitShape364 lpCombo364_6 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_2 : lpChunkValue tenOrbitShape364 lpCombo364_6 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_3 : lpChunkValue tenOrbitShape364 lpCombo364_6 3 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_6_4 : lpChunkValue tenOrbitShape364 lpCombo364_6 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_5 : lpChunkValue tenOrbitShape364 lpCombo364_6 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_6_6 : lpChunkValue tenOrbitShape364 lpCombo364_6 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_7 : lpChunkValue tenOrbitShape364 lpCombo364_6 7 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_6_8 : lpChunkValue tenOrbitShape364 lpCombo364_6 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_9 : lpChunkValue tenOrbitShape364 lpCombo364_6 9 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_6_10 : lpChunkValue tenOrbitShape364 lpCombo364_6 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_11 : lpChunkValue tenOrbitShape364 lpCombo364_6 11 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_6_12 : lpChunkValue tenOrbitShape364 lpCombo364_6 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_13 : lpChunkValue tenOrbitShape364 lpCombo364_6 13 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_6_14 : lpChunkValue tenOrbitShape364 lpCombo364_6 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_15 : lpChunkValue tenOrbitShape364 lpCombo364_6 15 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_6_16 : lpChunkValue tenOrbitShape364 lpCombo364_6 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_17 : lpChunkValue tenOrbitShape364 lpCombo364_6 17 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_6_18 : lpChunkValue tenOrbitShape364 lpCombo364_6 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_19 : lpChunkValue tenOrbitShape364 lpCombo364_6 19 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_6_20 : lpChunkValue tenOrbitShape364 lpCombo364_6 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_21 : lpChunkValue tenOrbitShape364 lpCombo364_6 21 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_6_22 : lpChunkValue tenOrbitShape364 lpCombo364_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_23 : lpChunkValue tenOrbitShape364 lpCombo364_6 23 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_6_24 : lpChunkValue tenOrbitShape364 lpCombo364_6 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_25 : lpChunkValue tenOrbitShape364 lpCombo364_6 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_6_26 : lpChunkValue tenOrbitShape364 lpCombo364_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_27 : lpChunkValue tenOrbitShape364 lpCombo364_6 27 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_6_28 : lpChunkValue tenOrbitShape364 lpCombo364_6 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_29 : lpChunkValue tenOrbitShape364 lpCombo364_6 29 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_6_30 : lpChunkValue tenOrbitShape364 lpCombo364_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_31 : lpChunkValue tenOrbitShape364 lpCombo364_6 31 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_6_32 : lpChunkValue tenOrbitShape364 lpCombo364_6 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_33 : lpChunkValue tenOrbitShape364 lpCombo364_6 33 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_6_34 : lpChunkValue tenOrbitShape364 lpCombo364_6 34 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_6_35 : lpChunkValue tenOrbitShape364 lpCombo364_6 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_6_36 : lpChunkValue tenOrbitShape364 lpCombo364_6 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_37 : lpChunkValue tenOrbitShape364 lpCombo364_6 37 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_6_38 : lpChunkValue tenOrbitShape364 lpCombo364_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_39 : lpChunkValue tenOrbitShape364 lpCombo364_6 39 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_6_40 : lpChunkValue tenOrbitShape364 lpCombo364_6 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_41 : lpChunkValue tenOrbitShape364 lpCombo364_6 41 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_6_42 : lpChunkValue tenOrbitShape364 lpCombo364_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_43 : lpChunkValue tenOrbitShape364 lpCombo364_6 43 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_6_44 : lpChunkValue tenOrbitShape364 lpCombo364_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_45 : lpChunkValue tenOrbitShape364 lpCombo364_6 45 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_6_46 : lpChunkValue tenOrbitShape364 lpCombo364_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_47 : lpChunkValue tenOrbitShape364 lpCombo364_6 47 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_6_48 : lpChunkValue tenOrbitShape364 lpCombo364_6 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_49 : lpChunkValue tenOrbitShape364 lpCombo364_6 49 = (-4:ℤ) := by decide +kernel
private theorem lpChunk364_6_50 : lpChunkValue tenOrbitShape364 lpCombo364_6 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_51 : lpChunkValue tenOrbitShape364 lpCombo364_6 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_6_52 : lpChunkValue tenOrbitShape364 lpCombo364_6 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_53 : lpChunkValue tenOrbitShape364 lpCombo364_6 53 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_6_54 : lpChunkValue tenOrbitShape364 lpCombo364_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_55 : lpChunkValue tenOrbitShape364 lpCombo364_6 55 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_6_56 : lpChunkValue tenOrbitShape364 lpCombo364_6 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_57 : lpChunkValue tenOrbitShape364 lpCombo364_6 57 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_6_58 : lpChunkValue tenOrbitShape364 lpCombo364_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_59 : lpChunkValue tenOrbitShape364 lpCombo364_6 59 = (-1:ℤ) := by decide +kernel
private theorem lpChunk364_6_60 : lpChunkValue tenOrbitShape364 lpCombo364_6 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_61 : lpChunkValue tenOrbitShape364 lpCombo364_6 61 = (-7:ℤ) := by decide +kernel
private theorem lpChunk364_6_62 : lpChunkValue tenOrbitShape364 lpCombo364_6 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_6_63 : lpChunkValue tenOrbitShape364 lpCombo364_6 63 = (-6:ℤ) := by decide +kernel
private theorem lpAll364_6 : ∀ j : Fin 64, lpChunkValue tenOrbitShape364 lpCombo364_6 j.val = lpChunkClaim364_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk364_6_0
  · exact lpChunk364_6_1
  · exact lpChunk364_6_2
  · exact lpChunk364_6_3
  · exact lpChunk364_6_4
  · exact lpChunk364_6_5
  · exact lpChunk364_6_6
  · exact lpChunk364_6_7
  · exact lpChunk364_6_8
  · exact lpChunk364_6_9
  · exact lpChunk364_6_10
  · exact lpChunk364_6_11
  · exact lpChunk364_6_12
  · exact lpChunk364_6_13
  · exact lpChunk364_6_14
  · exact lpChunk364_6_15
  · exact lpChunk364_6_16
  · exact lpChunk364_6_17
  · exact lpChunk364_6_18
  · exact lpChunk364_6_19
  · exact lpChunk364_6_20
  · exact lpChunk364_6_21
  · exact lpChunk364_6_22
  · exact lpChunk364_6_23
  · exact lpChunk364_6_24
  · exact lpChunk364_6_25
  · exact lpChunk364_6_26
  · exact lpChunk364_6_27
  · exact lpChunk364_6_28
  · exact lpChunk364_6_29
  · exact lpChunk364_6_30
  · exact lpChunk364_6_31
  · exact lpChunk364_6_32
  · exact lpChunk364_6_33
  · exact lpChunk364_6_34
  · exact lpChunk364_6_35
  · exact lpChunk364_6_36
  · exact lpChunk364_6_37
  · exact lpChunk364_6_38
  · exact lpChunk364_6_39
  · exact lpChunk364_6_40
  · exact lpChunk364_6_41
  · exact lpChunk364_6_42
  · exact lpChunk364_6_43
  · exact lpChunk364_6_44
  · exact lpChunk364_6_45
  · exact lpChunk364_6_46
  · exact lpChunk364_6_47
  · exact lpChunk364_6_48
  · exact lpChunk364_6_49
  · exact lpChunk364_6_50
  · exact lpChunk364_6_51
  · exact lpChunk364_6_52
  · exact lpChunk364_6_53
  · exact lpChunk364_6_54
  · exact lpChunk364_6_55
  · exact lpChunk364_6_56
  · exact lpChunk364_6_57
  · exact lpChunk364_6_58
  · exact lpChunk364_6_59
  · exact lpChunk364_6_60
  · exact lpChunk364_6_61
  · exact lpChunk364_6_62
  · exact lpChunk364_6_63
def lpNode364_6 : ShapeUnsat 10 tenOrbitShape364 lpAssume364_6 := .leaf lpCombo364_6
  (lpPass_from_chunks tenOrbitShape364 (shapeKnown 10 tenOrbitShape364) lpAssume364_6 lpCombo364_6 (fun j => lpChunkClaim364_6[j]!)
    (by decide +kernel) lpAll364_6 (by decide +kernel))

#print axioms lpNode364_6

end UnionClosedBoundary.FiniteMask
