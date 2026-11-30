import CardinalityTenOrbitCert228Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim228_7 : List ℤ := [-6, -16, -10, -16, -10, -16, -6, -8, -10, -15, -7, -8, -7, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -21, -17, -11, -6, -11, -6, -1, 0, -11, -6, -1, 0, -1, 0, 0, 0]
private theorem lpChunk228_7_0 : lpChunkValue tenOrbitShape228 lpCombo228_7 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk228_7_1 : lpChunkValue tenOrbitShape228 lpCombo228_7 1 = (-16:ℤ) := by decide +kernel
private theorem lpChunk228_7_2 : lpChunkValue tenOrbitShape228 lpCombo228_7 2 = (-10:ℤ) := by decide +kernel
private theorem lpChunk228_7_3 : lpChunkValue tenOrbitShape228 lpCombo228_7 3 = (-16:ℤ) := by decide +kernel
private theorem lpChunk228_7_4 : lpChunkValue tenOrbitShape228 lpCombo228_7 4 = (-10:ℤ) := by decide +kernel
private theorem lpChunk228_7_5 : lpChunkValue tenOrbitShape228 lpCombo228_7 5 = (-16:ℤ) := by decide +kernel
private theorem lpChunk228_7_6 : lpChunkValue tenOrbitShape228 lpCombo228_7 6 = (-6:ℤ) := by decide +kernel
private theorem lpChunk228_7_7 : lpChunkValue tenOrbitShape228 lpCombo228_7 7 = (-8:ℤ) := by decide +kernel
private theorem lpChunk228_7_8 : lpChunkValue tenOrbitShape228 lpCombo228_7 8 = (-10:ℤ) := by decide +kernel
private theorem lpChunk228_7_9 : lpChunkValue tenOrbitShape228 lpCombo228_7 9 = (-15:ℤ) := by decide +kernel
private theorem lpChunk228_7_10 : lpChunkValue tenOrbitShape228 lpCombo228_7 10 = (-7:ℤ) := by decide +kernel
private theorem lpChunk228_7_11 : lpChunkValue tenOrbitShape228 lpCombo228_7 11 = (-8:ℤ) := by decide +kernel
private theorem lpChunk228_7_12 : lpChunkValue tenOrbitShape228 lpCombo228_7 12 = (-7:ℤ) := by decide +kernel
private theorem lpChunk228_7_13 : lpChunkValue tenOrbitShape228 lpCombo228_7 13 = (-8:ℤ) := by decide +kernel
private theorem lpChunk228_7_14 : lpChunkValue tenOrbitShape228 lpCombo228_7 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_15 : lpChunkValue tenOrbitShape228 lpCombo228_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_16 : lpChunkValue tenOrbitShape228 lpCombo228_7 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_17 : lpChunkValue tenOrbitShape228 lpCombo228_7 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_18 : lpChunkValue tenOrbitShape228 lpCombo228_7 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_19 : lpChunkValue tenOrbitShape228 lpCombo228_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_20 : lpChunkValue tenOrbitShape228 lpCombo228_7 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_21 : lpChunkValue tenOrbitShape228 lpCombo228_7 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_22 : lpChunkValue tenOrbitShape228 lpCombo228_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_23 : lpChunkValue tenOrbitShape228 lpCombo228_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_24 : lpChunkValue tenOrbitShape228 lpCombo228_7 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_25 : lpChunkValue tenOrbitShape228 lpCombo228_7 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_26 : lpChunkValue tenOrbitShape228 lpCombo228_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_27 : lpChunkValue tenOrbitShape228 lpCombo228_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_28 : lpChunkValue tenOrbitShape228 lpCombo228_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_29 : lpChunkValue tenOrbitShape228 lpCombo228_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_30 : lpChunkValue tenOrbitShape228 lpCombo228_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_31 : lpChunkValue tenOrbitShape228 lpCombo228_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_32 : lpChunkValue tenOrbitShape228 lpCombo228_7 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_33 : lpChunkValue tenOrbitShape228 lpCombo228_7 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_34 : lpChunkValue tenOrbitShape228 lpCombo228_7 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_35 : lpChunkValue tenOrbitShape228 lpCombo228_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_36 : lpChunkValue tenOrbitShape228 lpCombo228_7 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_37 : lpChunkValue tenOrbitShape228 lpCombo228_7 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_38 : lpChunkValue tenOrbitShape228 lpCombo228_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_39 : lpChunkValue tenOrbitShape228 lpCombo228_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_40 : lpChunkValue tenOrbitShape228 lpCombo228_7 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_41 : lpChunkValue tenOrbitShape228 lpCombo228_7 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_42 : lpChunkValue tenOrbitShape228 lpCombo228_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_43 : lpChunkValue tenOrbitShape228 lpCombo228_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_44 : lpChunkValue tenOrbitShape228 lpCombo228_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_45 : lpChunkValue tenOrbitShape228 lpCombo228_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_46 : lpChunkValue tenOrbitShape228 lpCombo228_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_47 : lpChunkValue tenOrbitShape228 lpCombo228_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_48 : lpChunkValue tenOrbitShape228 lpCombo228_7 48 = (-21:ℤ) := by decide +kernel
private theorem lpChunk228_7_49 : lpChunkValue tenOrbitShape228 lpCombo228_7 49 = (-17:ℤ) := by decide +kernel
private theorem lpChunk228_7_50 : lpChunkValue tenOrbitShape228 lpCombo228_7 50 = (-11:ℤ) := by decide +kernel
private theorem lpChunk228_7_51 : lpChunkValue tenOrbitShape228 lpCombo228_7 51 = (-6:ℤ) := by decide +kernel
private theorem lpChunk228_7_52 : lpChunkValue tenOrbitShape228 lpCombo228_7 52 = (-11:ℤ) := by decide +kernel
private theorem lpChunk228_7_53 : lpChunkValue tenOrbitShape228 lpCombo228_7 53 = (-6:ℤ) := by decide +kernel
private theorem lpChunk228_7_54 : lpChunkValue tenOrbitShape228 lpCombo228_7 54 = (-1:ℤ) := by decide +kernel
private theorem lpChunk228_7_55 : lpChunkValue tenOrbitShape228 lpCombo228_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_56 : lpChunkValue tenOrbitShape228 lpCombo228_7 56 = (-11:ℤ) := by decide +kernel
private theorem lpChunk228_7_57 : lpChunkValue tenOrbitShape228 lpCombo228_7 57 = (-6:ℤ) := by decide +kernel
private theorem lpChunk228_7_58 : lpChunkValue tenOrbitShape228 lpCombo228_7 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk228_7_59 : lpChunkValue tenOrbitShape228 lpCombo228_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_60 : lpChunkValue tenOrbitShape228 lpCombo228_7 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk228_7_61 : lpChunkValue tenOrbitShape228 lpCombo228_7 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_62 : lpChunkValue tenOrbitShape228 lpCombo228_7 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_7_63 : lpChunkValue tenOrbitShape228 lpCombo228_7 63 = (0:ℤ) := by decide +kernel
private theorem lpAll228_7 : ∀ j : Fin 64, lpChunkValue tenOrbitShape228 lpCombo228_7 j.val = lpChunkClaim228_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk228_7_0
  · exact lpChunk228_7_1
  · exact lpChunk228_7_2
  · exact lpChunk228_7_3
  · exact lpChunk228_7_4
  · exact lpChunk228_7_5
  · exact lpChunk228_7_6
  · exact lpChunk228_7_7
  · exact lpChunk228_7_8
  · exact lpChunk228_7_9
  · exact lpChunk228_7_10
  · exact lpChunk228_7_11
  · exact lpChunk228_7_12
  · exact lpChunk228_7_13
  · exact lpChunk228_7_14
  · exact lpChunk228_7_15
  · exact lpChunk228_7_16
  · exact lpChunk228_7_17
  · exact lpChunk228_7_18
  · exact lpChunk228_7_19
  · exact lpChunk228_7_20
  · exact lpChunk228_7_21
  · exact lpChunk228_7_22
  · exact lpChunk228_7_23
  · exact lpChunk228_7_24
  · exact lpChunk228_7_25
  · exact lpChunk228_7_26
  · exact lpChunk228_7_27
  · exact lpChunk228_7_28
  · exact lpChunk228_7_29
  · exact lpChunk228_7_30
  · exact lpChunk228_7_31
  · exact lpChunk228_7_32
  · exact lpChunk228_7_33
  · exact lpChunk228_7_34
  · exact lpChunk228_7_35
  · exact lpChunk228_7_36
  · exact lpChunk228_7_37
  · exact lpChunk228_7_38
  · exact lpChunk228_7_39
  · exact lpChunk228_7_40
  · exact lpChunk228_7_41
  · exact lpChunk228_7_42
  · exact lpChunk228_7_43
  · exact lpChunk228_7_44
  · exact lpChunk228_7_45
  · exact lpChunk228_7_46
  · exact lpChunk228_7_47
  · exact lpChunk228_7_48
  · exact lpChunk228_7_49
  · exact lpChunk228_7_50
  · exact lpChunk228_7_51
  · exact lpChunk228_7_52
  · exact lpChunk228_7_53
  · exact lpChunk228_7_54
  · exact lpChunk228_7_55
  · exact lpChunk228_7_56
  · exact lpChunk228_7_57
  · exact lpChunk228_7_58
  · exact lpChunk228_7_59
  · exact lpChunk228_7_60
  · exact lpChunk228_7_61
  · exact lpChunk228_7_62
  · exact lpChunk228_7_63
def lpNode228_7 : ShapeUnsat 10 tenOrbitShape228 lpAssume228_7 := .leaf lpCombo228_7
  (lpPass_from_chunks tenOrbitShape228 (shapeKnown 10 tenOrbitShape228) lpAssume228_7 lpCombo228_7 (fun j => lpChunkClaim228_7[j]!)
    (by decide +kernel) lpAll228_7 (by decide +kernel))

#print axioms lpNode228_7

end UnionClosedBoundary.FiniteMask
