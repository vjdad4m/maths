import CardinalityTenOrbitCert147Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim147_4 : List ℤ := [-1, -6, -6, -27, -3, -9, -9, -12, -3, -11, -9, -12, -2, -4, -4, -2, -3, -9, -9, -12, -2, -4, -5, -2, -2, -3, -5, -2, 0, 0, 0, 0, -3, -9, -9, -12, -2, -4, -4, -2, -2, -5, -4, -2, 0, 0, 0, 0, -2, -4, -4, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk147_4_0 : lpChunkValue tenOrbitShape147 lpCombo147_4 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_4_1 : lpChunkValue tenOrbitShape147 lpCombo147_4 1 = (-6:ℤ) := by decide +kernel
private theorem lpChunk147_4_2 : lpChunkValue tenOrbitShape147 lpCombo147_4 2 = (-6:ℤ) := by decide +kernel
private theorem lpChunk147_4_3 : lpChunkValue tenOrbitShape147 lpCombo147_4 3 = (-27:ℤ) := by decide +kernel
private theorem lpChunk147_4_4 : lpChunkValue tenOrbitShape147 lpCombo147_4 4 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_4_5 : lpChunkValue tenOrbitShape147 lpCombo147_4 5 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_4_6 : lpChunkValue tenOrbitShape147 lpCombo147_4 6 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_4_7 : lpChunkValue tenOrbitShape147 lpCombo147_4 7 = (-12:ℤ) := by decide +kernel
private theorem lpChunk147_4_8 : lpChunkValue tenOrbitShape147 lpCombo147_4 8 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_4_9 : lpChunkValue tenOrbitShape147 lpCombo147_4 9 = (-11:ℤ) := by decide +kernel
private theorem lpChunk147_4_10 : lpChunkValue tenOrbitShape147 lpCombo147_4 10 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_4_11 : lpChunkValue tenOrbitShape147 lpCombo147_4 11 = (-12:ℤ) := by decide +kernel
private theorem lpChunk147_4_12 : lpChunkValue tenOrbitShape147 lpCombo147_4 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_13 : lpChunkValue tenOrbitShape147 lpCombo147_4 13 = (-4:ℤ) := by decide +kernel
private theorem lpChunk147_4_14 : lpChunkValue tenOrbitShape147 lpCombo147_4 14 = (-4:ℤ) := by decide +kernel
private theorem lpChunk147_4_15 : lpChunkValue tenOrbitShape147 lpCombo147_4 15 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_16 : lpChunkValue tenOrbitShape147 lpCombo147_4 16 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_4_17 : lpChunkValue tenOrbitShape147 lpCombo147_4 17 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_4_18 : lpChunkValue tenOrbitShape147 lpCombo147_4 18 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_4_19 : lpChunkValue tenOrbitShape147 lpCombo147_4 19 = (-12:ℤ) := by decide +kernel
private theorem lpChunk147_4_20 : lpChunkValue tenOrbitShape147 lpCombo147_4 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_21 : lpChunkValue tenOrbitShape147 lpCombo147_4 21 = (-4:ℤ) := by decide +kernel
private theorem lpChunk147_4_22 : lpChunkValue tenOrbitShape147 lpCombo147_4 22 = (-5:ℤ) := by decide +kernel
private theorem lpChunk147_4_23 : lpChunkValue tenOrbitShape147 lpCombo147_4 23 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_24 : lpChunkValue tenOrbitShape147 lpCombo147_4 24 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_25 : lpChunkValue tenOrbitShape147 lpCombo147_4 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_4_26 : lpChunkValue tenOrbitShape147 lpCombo147_4 26 = (-5:ℤ) := by decide +kernel
private theorem lpChunk147_4_27 : lpChunkValue tenOrbitShape147 lpCombo147_4 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_28 : lpChunkValue tenOrbitShape147 lpCombo147_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_29 : lpChunkValue tenOrbitShape147 lpCombo147_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_30 : lpChunkValue tenOrbitShape147 lpCombo147_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_31 : lpChunkValue tenOrbitShape147 lpCombo147_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_32 : lpChunkValue tenOrbitShape147 lpCombo147_4 32 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_4_33 : lpChunkValue tenOrbitShape147 lpCombo147_4 33 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_4_34 : lpChunkValue tenOrbitShape147 lpCombo147_4 34 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_4_35 : lpChunkValue tenOrbitShape147 lpCombo147_4 35 = (-12:ℤ) := by decide +kernel
private theorem lpChunk147_4_36 : lpChunkValue tenOrbitShape147 lpCombo147_4 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_37 : lpChunkValue tenOrbitShape147 lpCombo147_4 37 = (-4:ℤ) := by decide +kernel
private theorem lpChunk147_4_38 : lpChunkValue tenOrbitShape147 lpCombo147_4 38 = (-4:ℤ) := by decide +kernel
private theorem lpChunk147_4_39 : lpChunkValue tenOrbitShape147 lpCombo147_4 39 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_40 : lpChunkValue tenOrbitShape147 lpCombo147_4 40 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_41 : lpChunkValue tenOrbitShape147 lpCombo147_4 41 = (-5:ℤ) := by decide +kernel
private theorem lpChunk147_4_42 : lpChunkValue tenOrbitShape147 lpCombo147_4 42 = (-4:ℤ) := by decide +kernel
private theorem lpChunk147_4_43 : lpChunkValue tenOrbitShape147 lpCombo147_4 43 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_44 : lpChunkValue tenOrbitShape147 lpCombo147_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_45 : lpChunkValue tenOrbitShape147 lpCombo147_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_46 : lpChunkValue tenOrbitShape147 lpCombo147_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_47 : lpChunkValue tenOrbitShape147 lpCombo147_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_48 : lpChunkValue tenOrbitShape147 lpCombo147_4 48 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_49 : lpChunkValue tenOrbitShape147 lpCombo147_4 49 = (-4:ℤ) := by decide +kernel
private theorem lpChunk147_4_50 : lpChunkValue tenOrbitShape147 lpCombo147_4 50 = (-4:ℤ) := by decide +kernel
private theorem lpChunk147_4_51 : lpChunkValue tenOrbitShape147 lpCombo147_4 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_4_52 : lpChunkValue tenOrbitShape147 lpCombo147_4 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_53 : lpChunkValue tenOrbitShape147 lpCombo147_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_54 : lpChunkValue tenOrbitShape147 lpCombo147_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_55 : lpChunkValue tenOrbitShape147 lpCombo147_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_56 : lpChunkValue tenOrbitShape147 lpCombo147_4 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_57 : lpChunkValue tenOrbitShape147 lpCombo147_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_58 : lpChunkValue tenOrbitShape147 lpCombo147_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_59 : lpChunkValue tenOrbitShape147 lpCombo147_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_60 : lpChunkValue tenOrbitShape147 lpCombo147_4 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_61 : lpChunkValue tenOrbitShape147 lpCombo147_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_62 : lpChunkValue tenOrbitShape147 lpCombo147_4 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_4_63 : lpChunkValue tenOrbitShape147 lpCombo147_4 63 = (0:ℤ) := by decide +kernel
private theorem lpAll147_4 : ∀ j : Fin 64, lpChunkValue tenOrbitShape147 lpCombo147_4 j.val = lpChunkClaim147_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk147_4_0
  · exact lpChunk147_4_1
  · exact lpChunk147_4_2
  · exact lpChunk147_4_3
  · exact lpChunk147_4_4
  · exact lpChunk147_4_5
  · exact lpChunk147_4_6
  · exact lpChunk147_4_7
  · exact lpChunk147_4_8
  · exact lpChunk147_4_9
  · exact lpChunk147_4_10
  · exact lpChunk147_4_11
  · exact lpChunk147_4_12
  · exact lpChunk147_4_13
  · exact lpChunk147_4_14
  · exact lpChunk147_4_15
  · exact lpChunk147_4_16
  · exact lpChunk147_4_17
  · exact lpChunk147_4_18
  · exact lpChunk147_4_19
  · exact lpChunk147_4_20
  · exact lpChunk147_4_21
  · exact lpChunk147_4_22
  · exact lpChunk147_4_23
  · exact lpChunk147_4_24
  · exact lpChunk147_4_25
  · exact lpChunk147_4_26
  · exact lpChunk147_4_27
  · exact lpChunk147_4_28
  · exact lpChunk147_4_29
  · exact lpChunk147_4_30
  · exact lpChunk147_4_31
  · exact lpChunk147_4_32
  · exact lpChunk147_4_33
  · exact lpChunk147_4_34
  · exact lpChunk147_4_35
  · exact lpChunk147_4_36
  · exact lpChunk147_4_37
  · exact lpChunk147_4_38
  · exact lpChunk147_4_39
  · exact lpChunk147_4_40
  · exact lpChunk147_4_41
  · exact lpChunk147_4_42
  · exact lpChunk147_4_43
  · exact lpChunk147_4_44
  · exact lpChunk147_4_45
  · exact lpChunk147_4_46
  · exact lpChunk147_4_47
  · exact lpChunk147_4_48
  · exact lpChunk147_4_49
  · exact lpChunk147_4_50
  · exact lpChunk147_4_51
  · exact lpChunk147_4_52
  · exact lpChunk147_4_53
  · exact lpChunk147_4_54
  · exact lpChunk147_4_55
  · exact lpChunk147_4_56
  · exact lpChunk147_4_57
  · exact lpChunk147_4_58
  · exact lpChunk147_4_59
  · exact lpChunk147_4_60
  · exact lpChunk147_4_61
  · exact lpChunk147_4_62
  · exact lpChunk147_4_63
def lpNode147_4 : ShapeUnsat 10 tenOrbitShape147 lpAssume147_4 := .leaf lpCombo147_4
  (lpPass_from_chunks tenOrbitShape147 (shapeKnown 10 tenOrbitShape147) lpAssume147_4 lpCombo147_4 (fun j => lpChunkClaim147_4[j]!)
    (by decide +kernel) lpAll147_4 (by decide +kernel))

#print axioms lpNode147_4

end UnionClosedBoundary.FiniteMask
