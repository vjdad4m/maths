import CardinalityTenOrbitCert147Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim147_6 : List ℤ := [-1, 0, -1, -9, -1, -9, -9, -13, 0, -2, -2, -8, -2, -7, -8, -6, 0, -2, -2, -8, -3, -8, -8, -6, 0, -1, -1, -3, -1, -3, -3, -2, 0, -2, -2, -8, -2, -7, -8, -7, 0, -1, -1, -3, -1, -3, -3, -2, 0, -1, -1, -3, -1, -3, -3, -2, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk147_6_0 : lpChunkValue tenOrbitShape147 lpCombo147_6 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_1 : lpChunkValue tenOrbitShape147 lpCombo147_6 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_2 : lpChunkValue tenOrbitShape147 lpCombo147_6 2 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_3 : lpChunkValue tenOrbitShape147 lpCombo147_6 3 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_6_4 : lpChunkValue tenOrbitShape147 lpCombo147_6 4 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_5 : lpChunkValue tenOrbitShape147 lpCombo147_6 5 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_6_6 : lpChunkValue tenOrbitShape147 lpCombo147_6 6 = (-9:ℤ) := by decide +kernel
private theorem lpChunk147_6_7 : lpChunkValue tenOrbitShape147 lpCombo147_6 7 = (-13:ℤ) := by decide +kernel
private theorem lpChunk147_6_8 : lpChunkValue tenOrbitShape147 lpCombo147_6 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_9 : lpChunkValue tenOrbitShape147 lpCombo147_6 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_10 : lpChunkValue tenOrbitShape147 lpCombo147_6 10 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_11 : lpChunkValue tenOrbitShape147 lpCombo147_6 11 = (-8:ℤ) := by decide +kernel
private theorem lpChunk147_6_12 : lpChunkValue tenOrbitShape147 lpCombo147_6 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_13 : lpChunkValue tenOrbitShape147 lpCombo147_6 13 = (-7:ℤ) := by decide +kernel
private theorem lpChunk147_6_14 : lpChunkValue tenOrbitShape147 lpCombo147_6 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk147_6_15 : lpChunkValue tenOrbitShape147 lpCombo147_6 15 = (-6:ℤ) := by decide +kernel
private theorem lpChunk147_6_16 : lpChunkValue tenOrbitShape147 lpCombo147_6 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_17 : lpChunkValue tenOrbitShape147 lpCombo147_6 17 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_18 : lpChunkValue tenOrbitShape147 lpCombo147_6 18 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_19 : lpChunkValue tenOrbitShape147 lpCombo147_6 19 = (-8:ℤ) := by decide +kernel
private theorem lpChunk147_6_20 : lpChunkValue tenOrbitShape147 lpCombo147_6 20 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_6_21 : lpChunkValue tenOrbitShape147 lpCombo147_6 21 = (-8:ℤ) := by decide +kernel
private theorem lpChunk147_6_22 : lpChunkValue tenOrbitShape147 lpCombo147_6 22 = (-8:ℤ) := by decide +kernel
private theorem lpChunk147_6_23 : lpChunkValue tenOrbitShape147 lpCombo147_6 23 = (-6:ℤ) := by decide +kernel
private theorem lpChunk147_6_24 : lpChunkValue tenOrbitShape147 lpCombo147_6 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_25 : lpChunkValue tenOrbitShape147 lpCombo147_6 25 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_26 : lpChunkValue tenOrbitShape147 lpCombo147_6 26 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_27 : lpChunkValue tenOrbitShape147 lpCombo147_6 27 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_6_28 : lpChunkValue tenOrbitShape147 lpCombo147_6 28 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_29 : lpChunkValue tenOrbitShape147 lpCombo147_6 29 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_6_30 : lpChunkValue tenOrbitShape147 lpCombo147_6 30 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_6_31 : lpChunkValue tenOrbitShape147 lpCombo147_6 31 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_32 : lpChunkValue tenOrbitShape147 lpCombo147_6 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_33 : lpChunkValue tenOrbitShape147 lpCombo147_6 33 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_34 : lpChunkValue tenOrbitShape147 lpCombo147_6 34 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_35 : lpChunkValue tenOrbitShape147 lpCombo147_6 35 = (-8:ℤ) := by decide +kernel
private theorem lpChunk147_6_36 : lpChunkValue tenOrbitShape147 lpCombo147_6 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_37 : lpChunkValue tenOrbitShape147 lpCombo147_6 37 = (-7:ℤ) := by decide +kernel
private theorem lpChunk147_6_38 : lpChunkValue tenOrbitShape147 lpCombo147_6 38 = (-8:ℤ) := by decide +kernel
private theorem lpChunk147_6_39 : lpChunkValue tenOrbitShape147 lpCombo147_6 39 = (-7:ℤ) := by decide +kernel
private theorem lpChunk147_6_40 : lpChunkValue tenOrbitShape147 lpCombo147_6 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_41 : lpChunkValue tenOrbitShape147 lpCombo147_6 41 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_42 : lpChunkValue tenOrbitShape147 lpCombo147_6 42 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_43 : lpChunkValue tenOrbitShape147 lpCombo147_6 43 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_6_44 : lpChunkValue tenOrbitShape147 lpCombo147_6 44 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_45 : lpChunkValue tenOrbitShape147 lpCombo147_6 45 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_6_46 : lpChunkValue tenOrbitShape147 lpCombo147_6 46 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_6_47 : lpChunkValue tenOrbitShape147 lpCombo147_6 47 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_48 : lpChunkValue tenOrbitShape147 lpCombo147_6 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_49 : lpChunkValue tenOrbitShape147 lpCombo147_6 49 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_50 : lpChunkValue tenOrbitShape147 lpCombo147_6 50 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_51 : lpChunkValue tenOrbitShape147 lpCombo147_6 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_6_52 : lpChunkValue tenOrbitShape147 lpCombo147_6 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk147_6_53 : lpChunkValue tenOrbitShape147 lpCombo147_6 53 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_6_54 : lpChunkValue tenOrbitShape147 lpCombo147_6 54 = (-3:ℤ) := by decide +kernel
private theorem lpChunk147_6_55 : lpChunkValue tenOrbitShape147 lpCombo147_6 55 = (-2:ℤ) := by decide +kernel
private theorem lpChunk147_6_56 : lpChunkValue tenOrbitShape147 lpCombo147_6 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_57 : lpChunkValue tenOrbitShape147 lpCombo147_6 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_58 : lpChunkValue tenOrbitShape147 lpCombo147_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_59 : lpChunkValue tenOrbitShape147 lpCombo147_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_60 : lpChunkValue tenOrbitShape147 lpCombo147_6 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_61 : lpChunkValue tenOrbitShape147 lpCombo147_6 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_62 : lpChunkValue tenOrbitShape147 lpCombo147_6 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk147_6_63 : lpChunkValue tenOrbitShape147 lpCombo147_6 63 = (0:ℤ) := by decide +kernel
private theorem lpAll147_6 : ∀ j : Fin 64, lpChunkValue tenOrbitShape147 lpCombo147_6 j.val = lpChunkClaim147_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk147_6_0
  · exact lpChunk147_6_1
  · exact lpChunk147_6_2
  · exact lpChunk147_6_3
  · exact lpChunk147_6_4
  · exact lpChunk147_6_5
  · exact lpChunk147_6_6
  · exact lpChunk147_6_7
  · exact lpChunk147_6_8
  · exact lpChunk147_6_9
  · exact lpChunk147_6_10
  · exact lpChunk147_6_11
  · exact lpChunk147_6_12
  · exact lpChunk147_6_13
  · exact lpChunk147_6_14
  · exact lpChunk147_6_15
  · exact lpChunk147_6_16
  · exact lpChunk147_6_17
  · exact lpChunk147_6_18
  · exact lpChunk147_6_19
  · exact lpChunk147_6_20
  · exact lpChunk147_6_21
  · exact lpChunk147_6_22
  · exact lpChunk147_6_23
  · exact lpChunk147_6_24
  · exact lpChunk147_6_25
  · exact lpChunk147_6_26
  · exact lpChunk147_6_27
  · exact lpChunk147_6_28
  · exact lpChunk147_6_29
  · exact lpChunk147_6_30
  · exact lpChunk147_6_31
  · exact lpChunk147_6_32
  · exact lpChunk147_6_33
  · exact lpChunk147_6_34
  · exact lpChunk147_6_35
  · exact lpChunk147_6_36
  · exact lpChunk147_6_37
  · exact lpChunk147_6_38
  · exact lpChunk147_6_39
  · exact lpChunk147_6_40
  · exact lpChunk147_6_41
  · exact lpChunk147_6_42
  · exact lpChunk147_6_43
  · exact lpChunk147_6_44
  · exact lpChunk147_6_45
  · exact lpChunk147_6_46
  · exact lpChunk147_6_47
  · exact lpChunk147_6_48
  · exact lpChunk147_6_49
  · exact lpChunk147_6_50
  · exact lpChunk147_6_51
  · exact lpChunk147_6_52
  · exact lpChunk147_6_53
  · exact lpChunk147_6_54
  · exact lpChunk147_6_55
  · exact lpChunk147_6_56
  · exact lpChunk147_6_57
  · exact lpChunk147_6_58
  · exact lpChunk147_6_59
  · exact lpChunk147_6_60
  · exact lpChunk147_6_61
  · exact lpChunk147_6_62
  · exact lpChunk147_6_63
def lpNode147_6 : ShapeUnsat 10 tenOrbitShape147 lpAssume147_6 := .leaf lpCombo147_6
  (lpPass_from_chunks tenOrbitShape147 (shapeKnown 10 tenOrbitShape147) lpAssume147_6 lpCombo147_6 (fun j => lpChunkClaim147_6[j]!)
    (by decide +kernel) lpAll147_6 (by decide +kernel))

#print axioms lpNode147_6

end UnionClosedBoundary.FiniteMask
