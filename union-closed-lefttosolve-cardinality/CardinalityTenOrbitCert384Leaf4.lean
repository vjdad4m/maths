import CardinalityTenOrbitCert384Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim384_4 : List ℤ := [0, 0, -3, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, -12, 0, -13, 0, -7, 0, -4, 0, -7, 0, -2, 0, 0, 0, 0, 0, -12, 0, -13, 0, -7, 0, -4, 0, -7, 0, -2, 0, 0, 0, 0, 0, -45, 0, -28, 0, -22, 0, -8, 0, -21, 0, -7, 0, 0, 0, -4, -9]
private theorem lpChunk384_4_0 : lpChunkValue tenOrbitShape384 lpCombo384_4 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_1 : lpChunkValue tenOrbitShape384 lpCombo384_4 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_2 : lpChunkValue tenOrbitShape384 lpCombo384_4 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk384_4_3 : lpChunkValue tenOrbitShape384 lpCombo384_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_4 : lpChunkValue tenOrbitShape384 lpCombo384_4 4 = (-1:ℤ) := by decide +kernel
private theorem lpChunk384_4_5 : lpChunkValue tenOrbitShape384 lpCombo384_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_6 : lpChunkValue tenOrbitShape384 lpCombo384_4 6 = (-1:ℤ) := by decide +kernel
private theorem lpChunk384_4_7 : lpChunkValue tenOrbitShape384 lpCombo384_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_8 : lpChunkValue tenOrbitShape384 lpCombo384_4 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk384_4_9 : lpChunkValue tenOrbitShape384 lpCombo384_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_10 : lpChunkValue tenOrbitShape384 lpCombo384_4 10 = (-1:ℤ) := by decide +kernel
private theorem lpChunk384_4_11 : lpChunkValue tenOrbitShape384 lpCombo384_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_12 : lpChunkValue tenOrbitShape384 lpCombo384_4 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_13 : lpChunkValue tenOrbitShape384 lpCombo384_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_14 : lpChunkValue tenOrbitShape384 lpCombo384_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_15 : lpChunkValue tenOrbitShape384 lpCombo384_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_16 : lpChunkValue tenOrbitShape384 lpCombo384_4 16 = (-12:ℤ) := by decide +kernel
private theorem lpChunk384_4_17 : lpChunkValue tenOrbitShape384 lpCombo384_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_18 : lpChunkValue tenOrbitShape384 lpCombo384_4 18 = (-13:ℤ) := by decide +kernel
private theorem lpChunk384_4_19 : lpChunkValue tenOrbitShape384 lpCombo384_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_20 : lpChunkValue tenOrbitShape384 lpCombo384_4 20 = (-7:ℤ) := by decide +kernel
private theorem lpChunk384_4_21 : lpChunkValue tenOrbitShape384 lpCombo384_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_22 : lpChunkValue tenOrbitShape384 lpCombo384_4 22 = (-4:ℤ) := by decide +kernel
private theorem lpChunk384_4_23 : lpChunkValue tenOrbitShape384 lpCombo384_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_24 : lpChunkValue tenOrbitShape384 lpCombo384_4 24 = (-7:ℤ) := by decide +kernel
private theorem lpChunk384_4_25 : lpChunkValue tenOrbitShape384 lpCombo384_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_26 : lpChunkValue tenOrbitShape384 lpCombo384_4 26 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_4_27 : lpChunkValue tenOrbitShape384 lpCombo384_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_28 : lpChunkValue tenOrbitShape384 lpCombo384_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_29 : lpChunkValue tenOrbitShape384 lpCombo384_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_30 : lpChunkValue tenOrbitShape384 lpCombo384_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_31 : lpChunkValue tenOrbitShape384 lpCombo384_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_32 : lpChunkValue tenOrbitShape384 lpCombo384_4 32 = (-12:ℤ) := by decide +kernel
private theorem lpChunk384_4_33 : lpChunkValue tenOrbitShape384 lpCombo384_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_34 : lpChunkValue tenOrbitShape384 lpCombo384_4 34 = (-13:ℤ) := by decide +kernel
private theorem lpChunk384_4_35 : lpChunkValue tenOrbitShape384 lpCombo384_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_36 : lpChunkValue tenOrbitShape384 lpCombo384_4 36 = (-7:ℤ) := by decide +kernel
private theorem lpChunk384_4_37 : lpChunkValue tenOrbitShape384 lpCombo384_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_38 : lpChunkValue tenOrbitShape384 lpCombo384_4 38 = (-4:ℤ) := by decide +kernel
private theorem lpChunk384_4_39 : lpChunkValue tenOrbitShape384 lpCombo384_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_40 : lpChunkValue tenOrbitShape384 lpCombo384_4 40 = (-7:ℤ) := by decide +kernel
private theorem lpChunk384_4_41 : lpChunkValue tenOrbitShape384 lpCombo384_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_42 : lpChunkValue tenOrbitShape384 lpCombo384_4 42 = (-2:ℤ) := by decide +kernel
private theorem lpChunk384_4_43 : lpChunkValue tenOrbitShape384 lpCombo384_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_44 : lpChunkValue tenOrbitShape384 lpCombo384_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_45 : lpChunkValue tenOrbitShape384 lpCombo384_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_46 : lpChunkValue tenOrbitShape384 lpCombo384_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_47 : lpChunkValue tenOrbitShape384 lpCombo384_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_48 : lpChunkValue tenOrbitShape384 lpCombo384_4 48 = (-45:ℤ) := by decide +kernel
private theorem lpChunk384_4_49 : lpChunkValue tenOrbitShape384 lpCombo384_4 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_50 : lpChunkValue tenOrbitShape384 lpCombo384_4 50 = (-28:ℤ) := by decide +kernel
private theorem lpChunk384_4_51 : lpChunkValue tenOrbitShape384 lpCombo384_4 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_52 : lpChunkValue tenOrbitShape384 lpCombo384_4 52 = (-22:ℤ) := by decide +kernel
private theorem lpChunk384_4_53 : lpChunkValue tenOrbitShape384 lpCombo384_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_54 : lpChunkValue tenOrbitShape384 lpCombo384_4 54 = (-8:ℤ) := by decide +kernel
private theorem lpChunk384_4_55 : lpChunkValue tenOrbitShape384 lpCombo384_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_56 : lpChunkValue tenOrbitShape384 lpCombo384_4 56 = (-21:ℤ) := by decide +kernel
private theorem lpChunk384_4_57 : lpChunkValue tenOrbitShape384 lpCombo384_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_58 : lpChunkValue tenOrbitShape384 lpCombo384_4 58 = (-7:ℤ) := by decide +kernel
private theorem lpChunk384_4_59 : lpChunkValue tenOrbitShape384 lpCombo384_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_60 : lpChunkValue tenOrbitShape384 lpCombo384_4 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_61 : lpChunkValue tenOrbitShape384 lpCombo384_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk384_4_62 : lpChunkValue tenOrbitShape384 lpCombo384_4 62 = (-4:ℤ) := by decide +kernel
private theorem lpChunk384_4_63 : lpChunkValue tenOrbitShape384 lpCombo384_4 63 = (-9:ℤ) := by decide +kernel
private theorem lpAll384_4 : ∀ j : Fin 64, lpChunkValue tenOrbitShape384 lpCombo384_4 j.val = lpChunkClaim384_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk384_4_0
  · exact lpChunk384_4_1
  · exact lpChunk384_4_2
  · exact lpChunk384_4_3
  · exact lpChunk384_4_4
  · exact lpChunk384_4_5
  · exact lpChunk384_4_6
  · exact lpChunk384_4_7
  · exact lpChunk384_4_8
  · exact lpChunk384_4_9
  · exact lpChunk384_4_10
  · exact lpChunk384_4_11
  · exact lpChunk384_4_12
  · exact lpChunk384_4_13
  · exact lpChunk384_4_14
  · exact lpChunk384_4_15
  · exact lpChunk384_4_16
  · exact lpChunk384_4_17
  · exact lpChunk384_4_18
  · exact lpChunk384_4_19
  · exact lpChunk384_4_20
  · exact lpChunk384_4_21
  · exact lpChunk384_4_22
  · exact lpChunk384_4_23
  · exact lpChunk384_4_24
  · exact lpChunk384_4_25
  · exact lpChunk384_4_26
  · exact lpChunk384_4_27
  · exact lpChunk384_4_28
  · exact lpChunk384_4_29
  · exact lpChunk384_4_30
  · exact lpChunk384_4_31
  · exact lpChunk384_4_32
  · exact lpChunk384_4_33
  · exact lpChunk384_4_34
  · exact lpChunk384_4_35
  · exact lpChunk384_4_36
  · exact lpChunk384_4_37
  · exact lpChunk384_4_38
  · exact lpChunk384_4_39
  · exact lpChunk384_4_40
  · exact lpChunk384_4_41
  · exact lpChunk384_4_42
  · exact lpChunk384_4_43
  · exact lpChunk384_4_44
  · exact lpChunk384_4_45
  · exact lpChunk384_4_46
  · exact lpChunk384_4_47
  · exact lpChunk384_4_48
  · exact lpChunk384_4_49
  · exact lpChunk384_4_50
  · exact lpChunk384_4_51
  · exact lpChunk384_4_52
  · exact lpChunk384_4_53
  · exact lpChunk384_4_54
  · exact lpChunk384_4_55
  · exact lpChunk384_4_56
  · exact lpChunk384_4_57
  · exact lpChunk384_4_58
  · exact lpChunk384_4_59
  · exact lpChunk384_4_60
  · exact lpChunk384_4_61
  · exact lpChunk384_4_62
  · exact lpChunk384_4_63
def lpNode384_4 : ShapeUnsat 10 tenOrbitShape384 lpAssume384_4 := .leaf lpCombo384_4
  (lpPass_from_chunks tenOrbitShape384 (shapeKnown 10 tenOrbitShape384) lpAssume384_4 lpCombo384_4 (fun j => lpChunkClaim384_4[j]!)
    (by decide +kernel) lpAll384_4 (by decide +kernel))

#print axioms lpNode384_4

end UnionClosedBoundary.FiniteMask
