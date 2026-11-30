import CardinalityTenOrbitCert147Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim147_7 : List ℤ := [-1, -7, -8, -15, -8, -15, -20, -17, -6, -7, -12, 0, -12, 0, -12, -5, -5, -6, -11, 0, -9, 0, -10, -4, -3, -1, -3, 0, 0, -1, 0, 0, -7, -11, -15, -11, -15, -11, -16, -10, -8, 0, -6, 0, -6, 0, -5, -2, -7, 0, -6, 0, -6, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk147_7_0 : lpChunkValue tenOrbitShape147 lpCombo147_7 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_7_1 : lpChunkValue tenOrbitShape147 lpCombo147_7 1 = (-7:ℤ) := by decide +kernel
private theorem lpChunk147_7_2 : lpChunkValue tenOrbitShape147 lpCombo147_7 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk147_7_3 : lpChunkValue tenOrbitShape147 lpCombo147_7 3 = (-15:ℤ) := by decide +kernel
private theorem lpChunk147_7_4 : lpChunkValue tenOrbitShape147 lpCombo147_7 4 = (-8:ℤ) := by decide +kernel
private theorem lpChunk147_7_5 : lpChunkValue tenOrbitShape147 lpCombo147_7 5 = (-15:ℤ) := by decide +kernel
private theorem lpChunk147_7_6 : lpChunkValue tenOrbitShape147 lpCombo147_7 6 = (-20:ℤ) := by decide +kernel
private theorem lpChunk147_7_7 : lpChunkValue tenOrbitShape147 lpCombo147_7 7 = (-17:ℤ) := by decide +kernel
private theorem lpChunk147_7_8 : lpChunkValue tenOrbitShape147 lpCombo147_7 8 = (-6:ℤ) := by decide +kernel
private theorem lpChunk147_7_9 : lpChunkValue tenOrbitShape147 lpCombo147_7 9 = (-7:ℤ) := by decide +kernel
private theorem lpChunk147_7_10 : lpChunkValue tenOrbitShape147 lpCombo147_7 10 = (-12:ℤ) := by decide +kernel
private theorem lpChunk147_7_11 : lpChunkValue tenOrbitShape147 lpCombo147_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_12 : lpChunkValue tenOrbitShape147 lpCombo147_7 12 = (-12:ℤ) := by decide +kernel
private theorem lpChunk147_7_13 : lpChunkValue tenOrbitShape147 lpCombo147_7 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_14 : lpChunkValue tenOrbitShape147 lpCombo147_7 14 = (-12:ℤ) := by decide +kernel
private theorem lpChunk147_7_15 : lpChunkValue tenOrbitShape147 lpCombo147_7 15 = (-5:ℤ) := by decide +kernel
private theorem lpChunk147_7_16 : lpChunkValue tenOrbitShape147 lpCombo147_7 16 = (-5:ℤ) := by decide +kernel
private theorem lpChunk147_7_17 : lpChunkValue tenOrbitShape147 lpCombo147_7 17 = (-6:ℤ) := by decide +kernel
private theorem lpChunk147_7_18 : lpChunkValue tenOrbitShape147 lpCombo147_7 18 = (-11:ℤ) := by decide +kernel
private theorem lpChunk147_7_19 : lpChunkValue tenOrbitShape147 lpCombo147_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_20 : lpChunkValue tenOrbitShape147 lpCombo147_7 20 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_7_21 : lpChunkValue tenOrbitShape147 lpCombo147_7 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_22 : lpChunkValue tenOrbitShape147 lpCombo147_7 22 = (-10:ℤ) := by decide +kernel
private theorem lpChunk147_7_23 : lpChunkValue tenOrbitShape147 lpCombo147_7 23 = (-4:ℤ) := by decide +kernel
private theorem lpChunk147_7_24 : lpChunkValue tenOrbitShape147 lpCombo147_7 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_7_25 : lpChunkValue tenOrbitShape147 lpCombo147_7 25 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_7_26 : lpChunkValue tenOrbitShape147 lpCombo147_7 26 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_7_27 : lpChunkValue tenOrbitShape147 lpCombo147_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_28 : lpChunkValue tenOrbitShape147 lpCombo147_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_29 : lpChunkValue tenOrbitShape147 lpCombo147_7 29 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_7_30 : lpChunkValue tenOrbitShape147 lpCombo147_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_31 : lpChunkValue tenOrbitShape147 lpCombo147_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_32 : lpChunkValue tenOrbitShape147 lpCombo147_7 32 = (-7:ℤ) := by decide +kernel
private theorem lpChunk147_7_33 : lpChunkValue tenOrbitShape147 lpCombo147_7 33 = (-11:ℤ) := by decide +kernel
private theorem lpChunk147_7_34 : lpChunkValue tenOrbitShape147 lpCombo147_7 34 = (-15:ℤ) := by decide +kernel
private theorem lpChunk147_7_35 : lpChunkValue tenOrbitShape147 lpCombo147_7 35 = (-11:ℤ) := by decide +kernel
private theorem lpChunk147_7_36 : lpChunkValue tenOrbitShape147 lpCombo147_7 36 = (-15:ℤ) := by decide +kernel
private theorem lpChunk147_7_37 : lpChunkValue tenOrbitShape147 lpCombo147_7 37 = (-11:ℤ) := by decide +kernel
private theorem lpChunk147_7_38 : lpChunkValue tenOrbitShape147 lpCombo147_7 38 = (-16:ℤ) := by decide +kernel
private theorem lpChunk147_7_39 : lpChunkValue tenOrbitShape147 lpCombo147_7 39 = (-10:ℤ) := by decide +kernel
private theorem lpChunk147_7_40 : lpChunkValue tenOrbitShape147 lpCombo147_7 40 = (-8:ℤ) := by decide +kernel
private theorem lpChunk147_7_41 : lpChunkValue tenOrbitShape147 lpCombo147_7 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_42 : lpChunkValue tenOrbitShape147 lpCombo147_7 42 = (-6:ℤ) := by decide +kernel
private theorem lpChunk147_7_43 : lpChunkValue tenOrbitShape147 lpCombo147_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_44 : lpChunkValue tenOrbitShape147 lpCombo147_7 44 = (-6:ℤ) := by decide +kernel
private theorem lpChunk147_7_45 : lpChunkValue tenOrbitShape147 lpCombo147_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_46 : lpChunkValue tenOrbitShape147 lpCombo147_7 46 = (-5:ℤ) := by decide +kernel
private theorem lpChunk147_7_47 : lpChunkValue tenOrbitShape147 lpCombo147_7 47 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_7_48 : lpChunkValue tenOrbitShape147 lpCombo147_7 48 = (-7:ℤ) := by decide +kernel
private theorem lpChunk147_7_49 : lpChunkValue tenOrbitShape147 lpCombo147_7 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_50 : lpChunkValue tenOrbitShape147 lpCombo147_7 50 = (-6:ℤ) := by decide +kernel
private theorem lpChunk147_7_51 : lpChunkValue tenOrbitShape147 lpCombo147_7 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_52 : lpChunkValue tenOrbitShape147 lpCombo147_7 52 = (-6:ℤ) := by decide +kernel
private theorem lpChunk147_7_53 : lpChunkValue tenOrbitShape147 lpCombo147_7 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_54 : lpChunkValue tenOrbitShape147 lpCombo147_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_55 : lpChunkValue tenOrbitShape147 lpCombo147_7 55 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_7_56 : lpChunkValue tenOrbitShape147 lpCombo147_7 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_7_57 : lpChunkValue tenOrbitShape147 lpCombo147_7 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_58 : lpChunkValue tenOrbitShape147 lpCombo147_7 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_59 : lpChunkValue tenOrbitShape147 lpCombo147_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_60 : lpChunkValue tenOrbitShape147 lpCombo147_7 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_61 : lpChunkValue tenOrbitShape147 lpCombo147_7 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_62 : lpChunkValue tenOrbitShape147 lpCombo147_7 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_7_63 : lpChunkValue tenOrbitShape147 lpCombo147_7 63 = (0:ℤ) := by decide +kernel
private theorem lpAll147_7 : ∀ j : Fin 64, lpChunkValue tenOrbitShape147 lpCombo147_7 j.val = lpChunkClaim147_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk147_7_0
  · exact lpChunk147_7_1
  · exact lpChunk147_7_2
  · exact lpChunk147_7_3
  · exact lpChunk147_7_4
  · exact lpChunk147_7_5
  · exact lpChunk147_7_6
  · exact lpChunk147_7_7
  · exact lpChunk147_7_8
  · exact lpChunk147_7_9
  · exact lpChunk147_7_10
  · exact lpChunk147_7_11
  · exact lpChunk147_7_12
  · exact lpChunk147_7_13
  · exact lpChunk147_7_14
  · exact lpChunk147_7_15
  · exact lpChunk147_7_16
  · exact lpChunk147_7_17
  · exact lpChunk147_7_18
  · exact lpChunk147_7_19
  · exact lpChunk147_7_20
  · exact lpChunk147_7_21
  · exact lpChunk147_7_22
  · exact lpChunk147_7_23
  · exact lpChunk147_7_24
  · exact lpChunk147_7_25
  · exact lpChunk147_7_26
  · exact lpChunk147_7_27
  · exact lpChunk147_7_28
  · exact lpChunk147_7_29
  · exact lpChunk147_7_30
  · exact lpChunk147_7_31
  · exact lpChunk147_7_32
  · exact lpChunk147_7_33
  · exact lpChunk147_7_34
  · exact lpChunk147_7_35
  · exact lpChunk147_7_36
  · exact lpChunk147_7_37
  · exact lpChunk147_7_38
  · exact lpChunk147_7_39
  · exact lpChunk147_7_40
  · exact lpChunk147_7_41
  · exact lpChunk147_7_42
  · exact lpChunk147_7_43
  · exact lpChunk147_7_44
  · exact lpChunk147_7_45
  · exact lpChunk147_7_46
  · exact lpChunk147_7_47
  · exact lpChunk147_7_48
  · exact lpChunk147_7_49
  · exact lpChunk147_7_50
  · exact lpChunk147_7_51
  · exact lpChunk147_7_52
  · exact lpChunk147_7_53
  · exact lpChunk147_7_54
  · exact lpChunk147_7_55
  · exact lpChunk147_7_56
  · exact lpChunk147_7_57
  · exact lpChunk147_7_58
  · exact lpChunk147_7_59
  · exact lpChunk147_7_60
  · exact lpChunk147_7_61
  · exact lpChunk147_7_62
  · exact lpChunk147_7_63
def lpNode147_7 : ShapeUnsat 10 tenOrbitShape147 lpAssume147_7 := .leaf lpCombo147_7
  (lpPass_from_chunks tenOrbitShape147 (shapeKnown 10 tenOrbitShape147) lpAssume147_7 lpCombo147_7 (fun j => lpChunkClaim147_7[j]!)
    (by decide +kernel) lpAll147_7 (by decide +kernel))

#print axioms lpNode147_7

end UnionClosedBoundary.FiniteMask
