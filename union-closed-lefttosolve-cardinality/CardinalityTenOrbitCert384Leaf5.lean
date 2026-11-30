import CardinalityTenOrbitCert384Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim384_5 : List ℤ := [-3, 0, -12, 0, -4, 0, -26, 0, -2, 0, -12, 0, -2, 0, -20, 0, -2, 0, -12, 0, -3, 0, -19, 0, -1, 0, -4, 0, 0, 0, -6, 0, -2, 0, -13, 0, -2, 0, -20, 0, -1, 0, -6, 0, 0, 0, -5, 0, -1, 0, -6, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk384_5_0 : lpChunkValue tenOrbitShape384 lpCombo384_5 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk384_5_1 : lpChunkValue tenOrbitShape384 lpCombo384_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_2 : lpChunkValue tenOrbitShape384 lpCombo384_5 2 = (-12:ℤ) := by decide +kernel
private theorem lpChunk384_5_3 : lpChunkValue tenOrbitShape384 lpCombo384_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_4 : lpChunkValue tenOrbitShape384 lpCombo384_5 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk384_5_5 : lpChunkValue tenOrbitShape384 lpCombo384_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_6 : lpChunkValue tenOrbitShape384 lpCombo384_5 6 = (-26:ℤ) := by decide +kernel
private theorem lpChunk384_5_7 : lpChunkValue tenOrbitShape384 lpCombo384_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_8 : lpChunkValue tenOrbitShape384 lpCombo384_5 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_5_9 : lpChunkValue tenOrbitShape384 lpCombo384_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_10 : lpChunkValue tenOrbitShape384 lpCombo384_5 10 = (-12:ℤ) := by decide +kernel
private theorem lpChunk384_5_11 : lpChunkValue tenOrbitShape384 lpCombo384_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_12 : lpChunkValue tenOrbitShape384 lpCombo384_5 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_5_13 : lpChunkValue tenOrbitShape384 lpCombo384_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_14 : lpChunkValue tenOrbitShape384 lpCombo384_5 14 = (-20:ℤ) := by decide +kernel
private theorem lpChunk384_5_15 : lpChunkValue tenOrbitShape384 lpCombo384_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_16 : lpChunkValue tenOrbitShape384 lpCombo384_5 16 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_5_17 : lpChunkValue tenOrbitShape384 lpCombo384_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_18 : lpChunkValue tenOrbitShape384 lpCombo384_5 18 = (-12:ℤ) := by decide +kernel
private theorem lpChunk384_5_19 : lpChunkValue tenOrbitShape384 lpCombo384_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_20 : lpChunkValue tenOrbitShape384 lpCombo384_5 20 = (-3:ℤ) := by decide +kernel
private theorem lpChunk384_5_21 : lpChunkValue tenOrbitShape384 lpCombo384_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_22 : lpChunkValue tenOrbitShape384 lpCombo384_5 22 = (-19:ℤ) := by decide +kernel
private theorem lpChunk384_5_23 : lpChunkValue tenOrbitShape384 lpCombo384_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_24 : lpChunkValue tenOrbitShape384 lpCombo384_5 24 = (-1:ℤ) := by decide +kernel
private theorem lpChunk384_5_25 : lpChunkValue tenOrbitShape384 lpCombo384_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_26 : lpChunkValue tenOrbitShape384 lpCombo384_5 26 = (-4:ℤ) := by decide +kernel
private theorem lpChunk384_5_27 : lpChunkValue tenOrbitShape384 lpCombo384_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_28 : lpChunkValue tenOrbitShape384 lpCombo384_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_29 : lpChunkValue tenOrbitShape384 lpCombo384_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_30 : lpChunkValue tenOrbitShape384 lpCombo384_5 30 = (-6:ℤ) := by decide +kernel
private theorem lpChunk384_5_31 : lpChunkValue tenOrbitShape384 lpCombo384_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_32 : lpChunkValue tenOrbitShape384 lpCombo384_5 32 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_5_33 : lpChunkValue tenOrbitShape384 lpCombo384_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_34 : lpChunkValue tenOrbitShape384 lpCombo384_5 34 = (-13:ℤ) := by decide +kernel
private theorem lpChunk384_5_35 : lpChunkValue tenOrbitShape384 lpCombo384_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_36 : lpChunkValue tenOrbitShape384 lpCombo384_5 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_5_37 : lpChunkValue tenOrbitShape384 lpCombo384_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_38 : lpChunkValue tenOrbitShape384 lpCombo384_5 38 = (-20:ℤ) := by decide +kernel
private theorem lpChunk384_5_39 : lpChunkValue tenOrbitShape384 lpCombo384_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_40 : lpChunkValue tenOrbitShape384 lpCombo384_5 40 = (-1:ℤ) := by decide +kernel
private theorem lpChunk384_5_41 : lpChunkValue tenOrbitShape384 lpCombo384_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_42 : lpChunkValue tenOrbitShape384 lpCombo384_5 42 = (-6:ℤ) := by decide +kernel
private theorem lpChunk384_5_43 : lpChunkValue tenOrbitShape384 lpCombo384_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_44 : lpChunkValue tenOrbitShape384 lpCombo384_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_45 : lpChunkValue tenOrbitShape384 lpCombo384_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_46 : lpChunkValue tenOrbitShape384 lpCombo384_5 46 = (-5:ℤ) := by decide +kernel
private theorem lpChunk384_5_47 : lpChunkValue tenOrbitShape384 lpCombo384_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_48 : lpChunkValue tenOrbitShape384 lpCombo384_5 48 = (-1:ℤ) := by decide +kernel
private theorem lpChunk384_5_49 : lpChunkValue tenOrbitShape384 lpCombo384_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_50 : lpChunkValue tenOrbitShape384 lpCombo384_5 50 = (-6:ℤ) := by decide +kernel
private theorem lpChunk384_5_51 : lpChunkValue tenOrbitShape384 lpCombo384_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_52 : lpChunkValue tenOrbitShape384 lpCombo384_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_53 : lpChunkValue tenOrbitShape384 lpCombo384_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_54 : lpChunkValue tenOrbitShape384 lpCombo384_5 54 = (-6:ℤ) := by decide +kernel
private theorem lpChunk384_5_55 : lpChunkValue tenOrbitShape384 lpCombo384_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_56 : lpChunkValue tenOrbitShape384 lpCombo384_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_57 : lpChunkValue tenOrbitShape384 lpCombo384_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_58 : lpChunkValue tenOrbitShape384 lpCombo384_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_59 : lpChunkValue tenOrbitShape384 lpCombo384_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_60 : lpChunkValue tenOrbitShape384 lpCombo384_5 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_61 : lpChunkValue tenOrbitShape384 lpCombo384_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_62 : lpChunkValue tenOrbitShape384 lpCombo384_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_5_63 : lpChunkValue tenOrbitShape384 lpCombo384_5 63 = (0:ℤ) := by decide +kernel
private theorem lpAll384_5 : ∀ j : Fin 64, lpChunkValue tenOrbitShape384 lpCombo384_5 j.val = lpChunkClaim384_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk384_5_0
  · exact lpChunk384_5_1
  · exact lpChunk384_5_2
  · exact lpChunk384_5_3
  · exact lpChunk384_5_4
  · exact lpChunk384_5_5
  · exact lpChunk384_5_6
  · exact lpChunk384_5_7
  · exact lpChunk384_5_8
  · exact lpChunk384_5_9
  · exact lpChunk384_5_10
  · exact lpChunk384_5_11
  · exact lpChunk384_5_12
  · exact lpChunk384_5_13
  · exact lpChunk384_5_14
  · exact lpChunk384_5_15
  · exact lpChunk384_5_16
  · exact lpChunk384_5_17
  · exact lpChunk384_5_18
  · exact lpChunk384_5_19
  · exact lpChunk384_5_20
  · exact lpChunk384_5_21
  · exact lpChunk384_5_22
  · exact lpChunk384_5_23
  · exact lpChunk384_5_24
  · exact lpChunk384_5_25
  · exact lpChunk384_5_26
  · exact lpChunk384_5_27
  · exact lpChunk384_5_28
  · exact lpChunk384_5_29
  · exact lpChunk384_5_30
  · exact lpChunk384_5_31
  · exact lpChunk384_5_32
  · exact lpChunk384_5_33
  · exact lpChunk384_5_34
  · exact lpChunk384_5_35
  · exact lpChunk384_5_36
  · exact lpChunk384_5_37
  · exact lpChunk384_5_38
  · exact lpChunk384_5_39
  · exact lpChunk384_5_40
  · exact lpChunk384_5_41
  · exact lpChunk384_5_42
  · exact lpChunk384_5_43
  · exact lpChunk384_5_44
  · exact lpChunk384_5_45
  · exact lpChunk384_5_46
  · exact lpChunk384_5_47
  · exact lpChunk384_5_48
  · exact lpChunk384_5_49
  · exact lpChunk384_5_50
  · exact lpChunk384_5_51
  · exact lpChunk384_5_52
  · exact lpChunk384_5_53
  · exact lpChunk384_5_54
  · exact lpChunk384_5_55
  · exact lpChunk384_5_56
  · exact lpChunk384_5_57
  · exact lpChunk384_5_58
  · exact lpChunk384_5_59
  · exact lpChunk384_5_60
  · exact lpChunk384_5_61
  · exact lpChunk384_5_62
  · exact lpChunk384_5_63
def lpNode384_5 : ShapeUnsat 10 tenOrbitShape384 lpAssume384_5 := .leaf lpCombo384_5
  (lpPass_from_chunks tenOrbitShape384 (shapeKnown 10 tenOrbitShape384) lpAssume384_5 lpCombo384_5 (fun j => lpChunkClaim384_5[j]!)
    (by decide +kernel) lpAll384_5 (by decide +kernel))

#print axioms lpNode384_5

end UnionClosedBoundary.FiniteMask
