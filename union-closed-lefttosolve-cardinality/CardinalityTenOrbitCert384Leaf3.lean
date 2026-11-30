import CardinalityTenOrbitCert384Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim384_3 : List ℤ := [0, 0, -3, 0, 0, 0, -1, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, -4, 0, -8, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, -2, 0, -2, 0, -5, 0, 0, 0, -3, 0, -2, 0, -5, 0, 0, 0, 0, 0, -3, 0, -2, 0, 0, 0, -14, -30]
private theorem lpChunk384_3_0 : lpChunkValue tenOrbitShape384 lpCombo384_3 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_1 : lpChunkValue tenOrbitShape384 lpCombo384_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_2 : lpChunkValue tenOrbitShape384 lpCombo384_3 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk384_3_3 : lpChunkValue tenOrbitShape384 lpCombo384_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_4 : lpChunkValue tenOrbitShape384 lpCombo384_3 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_5 : lpChunkValue tenOrbitShape384 lpCombo384_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_6 : lpChunkValue tenOrbitShape384 lpCombo384_3 6 = (-1:ℤ) := by decide +kernel
private theorem lpChunk384_3_7 : lpChunkValue tenOrbitShape384 lpCombo384_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_8 : lpChunkValue tenOrbitShape384 lpCombo384_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_9 : lpChunkValue tenOrbitShape384 lpCombo384_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_10 : lpChunkValue tenOrbitShape384 lpCombo384_3 10 = (-12:ℤ) := by decide +kernel
private theorem lpChunk384_3_11 : lpChunkValue tenOrbitShape384 lpCombo384_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_12 : lpChunkValue tenOrbitShape384 lpCombo384_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_13 : lpChunkValue tenOrbitShape384 lpCombo384_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_14 : lpChunkValue tenOrbitShape384 lpCombo384_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_15 : lpChunkValue tenOrbitShape384 lpCombo384_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_16 : lpChunkValue tenOrbitShape384 lpCombo384_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_17 : lpChunkValue tenOrbitShape384 lpCombo384_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_18 : lpChunkValue tenOrbitShape384 lpCombo384_3 18 = (-12:ℤ) := by decide +kernel
private theorem lpChunk384_3_19 : lpChunkValue tenOrbitShape384 lpCombo384_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_20 : lpChunkValue tenOrbitShape384 lpCombo384_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_21 : lpChunkValue tenOrbitShape384 lpCombo384_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_22 : lpChunkValue tenOrbitShape384 lpCombo384_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_23 : lpChunkValue tenOrbitShape384 lpCombo384_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_24 : lpChunkValue tenOrbitShape384 lpCombo384_3 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk384_3_25 : lpChunkValue tenOrbitShape384 lpCombo384_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_26 : lpChunkValue tenOrbitShape384 lpCombo384_3 26 = (-8:ℤ) := by decide +kernel
private theorem lpChunk384_3_27 : lpChunkValue tenOrbitShape384 lpCombo384_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_28 : lpChunkValue tenOrbitShape384 lpCombo384_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_29 : lpChunkValue tenOrbitShape384 lpCombo384_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_30 : lpChunkValue tenOrbitShape384 lpCombo384_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_31 : lpChunkValue tenOrbitShape384 lpCombo384_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_32 : lpChunkValue tenOrbitShape384 lpCombo384_3 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_33 : lpChunkValue tenOrbitShape384 lpCombo384_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_34 : lpChunkValue tenOrbitShape384 lpCombo384_3 34 = (-8:ℤ) := by decide +kernel
private theorem lpChunk384_3_35 : lpChunkValue tenOrbitShape384 lpCombo384_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_36 : lpChunkValue tenOrbitShape384 lpCombo384_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_37 : lpChunkValue tenOrbitShape384 lpCombo384_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_38 : lpChunkValue tenOrbitShape384 lpCombo384_3 38 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_3_39 : lpChunkValue tenOrbitShape384 lpCombo384_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_40 : lpChunkValue tenOrbitShape384 lpCombo384_3 40 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_3_41 : lpChunkValue tenOrbitShape384 lpCombo384_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_42 : lpChunkValue tenOrbitShape384 lpCombo384_3 42 = (-5:ℤ) := by decide +kernel
private theorem lpChunk384_3_43 : lpChunkValue tenOrbitShape384 lpCombo384_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_44 : lpChunkValue tenOrbitShape384 lpCombo384_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_45 : lpChunkValue tenOrbitShape384 lpCombo384_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_46 : lpChunkValue tenOrbitShape384 lpCombo384_3 46 = (-3:ℤ) := by decide +kernel
private theorem lpChunk384_3_47 : lpChunkValue tenOrbitShape384 lpCombo384_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_48 : lpChunkValue tenOrbitShape384 lpCombo384_3 48 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_3_49 : lpChunkValue tenOrbitShape384 lpCombo384_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_50 : lpChunkValue tenOrbitShape384 lpCombo384_3 50 = (-5:ℤ) := by decide +kernel
private theorem lpChunk384_3_51 : lpChunkValue tenOrbitShape384 lpCombo384_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_52 : lpChunkValue tenOrbitShape384 lpCombo384_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_53 : lpChunkValue tenOrbitShape384 lpCombo384_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_54 : lpChunkValue tenOrbitShape384 lpCombo384_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_55 : lpChunkValue tenOrbitShape384 lpCombo384_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_56 : lpChunkValue tenOrbitShape384 lpCombo384_3 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk384_3_57 : lpChunkValue tenOrbitShape384 lpCombo384_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_58 : lpChunkValue tenOrbitShape384 lpCombo384_3 58 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_3_59 : lpChunkValue tenOrbitShape384 lpCombo384_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_60 : lpChunkValue tenOrbitShape384 lpCombo384_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_61 : lpChunkValue tenOrbitShape384 lpCombo384_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_3_62 : lpChunkValue tenOrbitShape384 lpCombo384_3 62 = (-14:ℤ) := by decide +kernel
private theorem lpChunk384_3_63 : lpChunkValue tenOrbitShape384 lpCombo384_3 63 = (-30:ℤ) := by decide +kernel
private theorem lpAll384_3 : ∀ j : Fin 64, lpChunkValue tenOrbitShape384 lpCombo384_3 j.val = lpChunkClaim384_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk384_3_0
  · exact lpChunk384_3_1
  · exact lpChunk384_3_2
  · exact lpChunk384_3_3
  · exact lpChunk384_3_4
  · exact lpChunk384_3_5
  · exact lpChunk384_3_6
  · exact lpChunk384_3_7
  · exact lpChunk384_3_8
  · exact lpChunk384_3_9
  · exact lpChunk384_3_10
  · exact lpChunk384_3_11
  · exact lpChunk384_3_12
  · exact lpChunk384_3_13
  · exact lpChunk384_3_14
  · exact lpChunk384_3_15
  · exact lpChunk384_3_16
  · exact lpChunk384_3_17
  · exact lpChunk384_3_18
  · exact lpChunk384_3_19
  · exact lpChunk384_3_20
  · exact lpChunk384_3_21
  · exact lpChunk384_3_22
  · exact lpChunk384_3_23
  · exact lpChunk384_3_24
  · exact lpChunk384_3_25
  · exact lpChunk384_3_26
  · exact lpChunk384_3_27
  · exact lpChunk384_3_28
  · exact lpChunk384_3_29
  · exact lpChunk384_3_30
  · exact lpChunk384_3_31
  · exact lpChunk384_3_32
  · exact lpChunk384_3_33
  · exact lpChunk384_3_34
  · exact lpChunk384_3_35
  · exact lpChunk384_3_36
  · exact lpChunk384_3_37
  · exact lpChunk384_3_38
  · exact lpChunk384_3_39
  · exact lpChunk384_3_40
  · exact lpChunk384_3_41
  · exact lpChunk384_3_42
  · exact lpChunk384_3_43
  · exact lpChunk384_3_44
  · exact lpChunk384_3_45
  · exact lpChunk384_3_46
  · exact lpChunk384_3_47
  · exact lpChunk384_3_48
  · exact lpChunk384_3_49
  · exact lpChunk384_3_50
  · exact lpChunk384_3_51
  · exact lpChunk384_3_52
  · exact lpChunk384_3_53
  · exact lpChunk384_3_54
  · exact lpChunk384_3_55
  · exact lpChunk384_3_56
  · exact lpChunk384_3_57
  · exact lpChunk384_3_58
  · exact lpChunk384_3_59
  · exact lpChunk384_3_60
  · exact lpChunk384_3_61
  · exact lpChunk384_3_62
  · exact lpChunk384_3_63
def lpNode384_3 : ShapeUnsat 10 tenOrbitShape384 lpAssume384_3 := .leaf lpCombo384_3
  (lpPass_from_chunks tenOrbitShape384 (shapeKnown 10 tenOrbitShape384) lpAssume384_3 lpCombo384_3 (fun j => lpChunkClaim384_3[j]!)
    (by decide +kernel) lpAll384_3 (by decide +kernel))

#print axioms lpNode384_3

end UnionClosedBoundary.FiniteMask
