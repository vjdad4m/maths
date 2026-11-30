import CardinalityTenOrbitCert364Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim364_5 : List ℤ := [0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 0, 0, 0, 0, -16, 0, -2, -2, 0, -2, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, -15, 0, -2, -2, 0, -2, 0, 0, -5, 0, -2, -2, 0, -2, 0, 0, -6, 0, -6, -13, -5, -6, -6, -5, -87]
private theorem lpChunk364_5_0 : lpChunkValue tenOrbitShape364 lpCombo364_5 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_1 : lpChunkValue tenOrbitShape364 lpCombo364_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_2 : lpChunkValue tenOrbitShape364 lpCombo364_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_3 : lpChunkValue tenOrbitShape364 lpCombo364_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_4 : lpChunkValue tenOrbitShape364 lpCombo364_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_5 : lpChunkValue tenOrbitShape364 lpCombo364_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_6 : lpChunkValue tenOrbitShape364 lpCombo364_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_7 : lpChunkValue tenOrbitShape364 lpCombo364_5 7 = (-3:ℤ) := by decide +kernel
private theorem lpChunk364_5_8 : lpChunkValue tenOrbitShape364 lpCombo364_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_9 : lpChunkValue tenOrbitShape364 lpCombo364_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_10 : lpChunkValue tenOrbitShape364 lpCombo364_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_11 : lpChunkValue tenOrbitShape364 lpCombo364_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_12 : lpChunkValue tenOrbitShape364 lpCombo364_5 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_13 : lpChunkValue tenOrbitShape364 lpCombo364_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_14 : lpChunkValue tenOrbitShape364 lpCombo364_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_15 : lpChunkValue tenOrbitShape364 lpCombo364_5 15 = (-15:ℤ) := by decide +kernel
private theorem lpChunk364_5_16 : lpChunkValue tenOrbitShape364 lpCombo364_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_17 : lpChunkValue tenOrbitShape364 lpCombo364_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_18 : lpChunkValue tenOrbitShape364 lpCombo364_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_19 : lpChunkValue tenOrbitShape364 lpCombo364_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_20 : lpChunkValue tenOrbitShape364 lpCombo364_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_21 : lpChunkValue tenOrbitShape364 lpCombo364_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_22 : lpChunkValue tenOrbitShape364 lpCombo364_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_23 : lpChunkValue tenOrbitShape364 lpCombo364_5 23 = (-16:ℤ) := by decide +kernel
private theorem lpChunk364_5_24 : lpChunkValue tenOrbitShape364 lpCombo364_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_25 : lpChunkValue tenOrbitShape364 lpCombo364_5 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_5_26 : lpChunkValue tenOrbitShape364 lpCombo364_5 26 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_5_27 : lpChunkValue tenOrbitShape364 lpCombo364_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_28 : lpChunkValue tenOrbitShape364 lpCombo364_5 28 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_5_29 : lpChunkValue tenOrbitShape364 lpCombo364_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_30 : lpChunkValue tenOrbitShape364 lpCombo364_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_31 : lpChunkValue tenOrbitShape364 lpCombo364_5 31 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_5_32 : lpChunkValue tenOrbitShape364 lpCombo364_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_33 : lpChunkValue tenOrbitShape364 lpCombo364_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_34 : lpChunkValue tenOrbitShape364 lpCombo364_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_35 : lpChunkValue tenOrbitShape364 lpCombo364_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_36 : lpChunkValue tenOrbitShape364 lpCombo364_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_37 : lpChunkValue tenOrbitShape364 lpCombo364_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_38 : lpChunkValue tenOrbitShape364 lpCombo364_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_39 : lpChunkValue tenOrbitShape364 lpCombo364_5 39 = (-15:ℤ) := by decide +kernel
private theorem lpChunk364_5_40 : lpChunkValue tenOrbitShape364 lpCombo364_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_41 : lpChunkValue tenOrbitShape364 lpCombo364_5 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_5_42 : lpChunkValue tenOrbitShape364 lpCombo364_5 42 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_5_43 : lpChunkValue tenOrbitShape364 lpCombo364_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_44 : lpChunkValue tenOrbitShape364 lpCombo364_5 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_5_45 : lpChunkValue tenOrbitShape364 lpCombo364_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_46 : lpChunkValue tenOrbitShape364 lpCombo364_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_47 : lpChunkValue tenOrbitShape364 lpCombo364_5 47 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_5_48 : lpChunkValue tenOrbitShape364 lpCombo364_5 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_49 : lpChunkValue tenOrbitShape364 lpCombo364_5 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_5_50 : lpChunkValue tenOrbitShape364 lpCombo364_5 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_5_51 : lpChunkValue tenOrbitShape364 lpCombo364_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_52 : lpChunkValue tenOrbitShape364 lpCombo364_5 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk364_5_53 : lpChunkValue tenOrbitShape364 lpCombo364_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_54 : lpChunkValue tenOrbitShape364 lpCombo364_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_55 : lpChunkValue tenOrbitShape364 lpCombo364_5 55 = (-6:ℤ) := by decide +kernel
private theorem lpChunk364_5_56 : lpChunkValue tenOrbitShape364 lpCombo364_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk364_5_57 : lpChunkValue tenOrbitShape364 lpCombo364_5 57 = (-6:ℤ) := by decide +kernel
private theorem lpChunk364_5_58 : lpChunkValue tenOrbitShape364 lpCombo364_5 58 = (-13:ℤ) := by decide +kernel
private theorem lpChunk364_5_59 : lpChunkValue tenOrbitShape364 lpCombo364_5 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_5_60 : lpChunkValue tenOrbitShape364 lpCombo364_5 60 = (-6:ℤ) := by decide +kernel
private theorem lpChunk364_5_61 : lpChunkValue tenOrbitShape364 lpCombo364_5 61 = (-6:ℤ) := by decide +kernel
private theorem lpChunk364_5_62 : lpChunkValue tenOrbitShape364 lpCombo364_5 62 = (-5:ℤ) := by decide +kernel
private theorem lpChunk364_5_63 : lpChunkValue tenOrbitShape364 lpCombo364_5 63 = (-87:ℤ) := by decide +kernel
private theorem lpAll364_5 : ∀ j : Fin 64, lpChunkValue tenOrbitShape364 lpCombo364_5 j.val = lpChunkClaim364_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk364_5_0
  · exact lpChunk364_5_1
  · exact lpChunk364_5_2
  · exact lpChunk364_5_3
  · exact lpChunk364_5_4
  · exact lpChunk364_5_5
  · exact lpChunk364_5_6
  · exact lpChunk364_5_7
  · exact lpChunk364_5_8
  · exact lpChunk364_5_9
  · exact lpChunk364_5_10
  · exact lpChunk364_5_11
  · exact lpChunk364_5_12
  · exact lpChunk364_5_13
  · exact lpChunk364_5_14
  · exact lpChunk364_5_15
  · exact lpChunk364_5_16
  · exact lpChunk364_5_17
  · exact lpChunk364_5_18
  · exact lpChunk364_5_19
  · exact lpChunk364_5_20
  · exact lpChunk364_5_21
  · exact lpChunk364_5_22
  · exact lpChunk364_5_23
  · exact lpChunk364_5_24
  · exact lpChunk364_5_25
  · exact lpChunk364_5_26
  · exact lpChunk364_5_27
  · exact lpChunk364_5_28
  · exact lpChunk364_5_29
  · exact lpChunk364_5_30
  · exact lpChunk364_5_31
  · exact lpChunk364_5_32
  · exact lpChunk364_5_33
  · exact lpChunk364_5_34
  · exact lpChunk364_5_35
  · exact lpChunk364_5_36
  · exact lpChunk364_5_37
  · exact lpChunk364_5_38
  · exact lpChunk364_5_39
  · exact lpChunk364_5_40
  · exact lpChunk364_5_41
  · exact lpChunk364_5_42
  · exact lpChunk364_5_43
  · exact lpChunk364_5_44
  · exact lpChunk364_5_45
  · exact lpChunk364_5_46
  · exact lpChunk364_5_47
  · exact lpChunk364_5_48
  · exact lpChunk364_5_49
  · exact lpChunk364_5_50
  · exact lpChunk364_5_51
  · exact lpChunk364_5_52
  · exact lpChunk364_5_53
  · exact lpChunk364_5_54
  · exact lpChunk364_5_55
  · exact lpChunk364_5_56
  · exact lpChunk364_5_57
  · exact lpChunk364_5_58
  · exact lpChunk364_5_59
  · exact lpChunk364_5_60
  · exact lpChunk364_5_61
  · exact lpChunk364_5_62
  · exact lpChunk364_5_63
def lpNode364_5 : ShapeUnsat 10 tenOrbitShape364 lpAssume364_5 := .leaf lpCombo364_5
  (lpPass_from_chunks tenOrbitShape364 (shapeKnown 10 tenOrbitShape364) lpAssume364_5 lpCombo364_5 (fun j => lpChunkClaim364_5[j]!)
    (by decide +kernel) lpAll364_5 (by decide +kernel))

#print axioms lpNode364_5

end UnionClosedBoundary.FiniteMask
