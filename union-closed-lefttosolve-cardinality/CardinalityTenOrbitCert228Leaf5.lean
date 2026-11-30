import CardinalityTenOrbitCert228Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim228_5 : List ℤ := [-1, -6, -6, -13, -6, -13, -13, -17, -6, -13, -13, -17, -13, -17, -17, -22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24]
private theorem lpChunk228_5_0 : lpChunkValue tenOrbitShape228 lpCombo228_5 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk228_5_1 : lpChunkValue tenOrbitShape228 lpCombo228_5 1 = (-6:ℤ) := by decide +kernel
private theorem lpChunk228_5_2 : lpChunkValue tenOrbitShape228 lpCombo228_5 2 = (-6:ℤ) := by decide +kernel
private theorem lpChunk228_5_3 : lpChunkValue tenOrbitShape228 lpCombo228_5 3 = (-13:ℤ) := by decide +kernel
private theorem lpChunk228_5_4 : lpChunkValue tenOrbitShape228 lpCombo228_5 4 = (-6:ℤ) := by decide +kernel
private theorem lpChunk228_5_5 : lpChunkValue tenOrbitShape228 lpCombo228_5 5 = (-13:ℤ) := by decide +kernel
private theorem lpChunk228_5_6 : lpChunkValue tenOrbitShape228 lpCombo228_5 6 = (-13:ℤ) := by decide +kernel
private theorem lpChunk228_5_7 : lpChunkValue tenOrbitShape228 lpCombo228_5 7 = (-17:ℤ) := by decide +kernel
private theorem lpChunk228_5_8 : lpChunkValue tenOrbitShape228 lpCombo228_5 8 = (-6:ℤ) := by decide +kernel
private theorem lpChunk228_5_9 : lpChunkValue tenOrbitShape228 lpCombo228_5 9 = (-13:ℤ) := by decide +kernel
private theorem lpChunk228_5_10 : lpChunkValue tenOrbitShape228 lpCombo228_5 10 = (-13:ℤ) := by decide +kernel
private theorem lpChunk228_5_11 : lpChunkValue tenOrbitShape228 lpCombo228_5 11 = (-17:ℤ) := by decide +kernel
private theorem lpChunk228_5_12 : lpChunkValue tenOrbitShape228 lpCombo228_5 12 = (-13:ℤ) := by decide +kernel
private theorem lpChunk228_5_13 : lpChunkValue tenOrbitShape228 lpCombo228_5 13 = (-17:ℤ) := by decide +kernel
private theorem lpChunk228_5_14 : lpChunkValue tenOrbitShape228 lpCombo228_5 14 = (-17:ℤ) := by decide +kernel
private theorem lpChunk228_5_15 : lpChunkValue tenOrbitShape228 lpCombo228_5 15 = (-22:ℤ) := by decide +kernel
private theorem lpChunk228_5_16 : lpChunkValue tenOrbitShape228 lpCombo228_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_17 : lpChunkValue tenOrbitShape228 lpCombo228_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_18 : lpChunkValue tenOrbitShape228 lpCombo228_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_19 : lpChunkValue tenOrbitShape228 lpCombo228_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_20 : lpChunkValue tenOrbitShape228 lpCombo228_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_21 : lpChunkValue tenOrbitShape228 lpCombo228_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_22 : lpChunkValue tenOrbitShape228 lpCombo228_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_23 : lpChunkValue tenOrbitShape228 lpCombo228_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_24 : lpChunkValue tenOrbitShape228 lpCombo228_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_25 : lpChunkValue tenOrbitShape228 lpCombo228_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_26 : lpChunkValue tenOrbitShape228 lpCombo228_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_27 : lpChunkValue tenOrbitShape228 lpCombo228_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_28 : lpChunkValue tenOrbitShape228 lpCombo228_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_29 : lpChunkValue tenOrbitShape228 lpCombo228_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_30 : lpChunkValue tenOrbitShape228 lpCombo228_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_31 : lpChunkValue tenOrbitShape228 lpCombo228_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_32 : lpChunkValue tenOrbitShape228 lpCombo228_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_33 : lpChunkValue tenOrbitShape228 lpCombo228_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_34 : lpChunkValue tenOrbitShape228 lpCombo228_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_35 : lpChunkValue tenOrbitShape228 lpCombo228_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_36 : lpChunkValue tenOrbitShape228 lpCombo228_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_37 : lpChunkValue tenOrbitShape228 lpCombo228_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_38 : lpChunkValue tenOrbitShape228 lpCombo228_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_39 : lpChunkValue tenOrbitShape228 lpCombo228_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_40 : lpChunkValue tenOrbitShape228 lpCombo228_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_41 : lpChunkValue tenOrbitShape228 lpCombo228_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_42 : lpChunkValue tenOrbitShape228 lpCombo228_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_43 : lpChunkValue tenOrbitShape228 lpCombo228_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_44 : lpChunkValue tenOrbitShape228 lpCombo228_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_45 : lpChunkValue tenOrbitShape228 lpCombo228_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_46 : lpChunkValue tenOrbitShape228 lpCombo228_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_47 : lpChunkValue tenOrbitShape228 lpCombo228_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_48 : lpChunkValue tenOrbitShape228 lpCombo228_5 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_49 : lpChunkValue tenOrbitShape228 lpCombo228_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_50 : lpChunkValue tenOrbitShape228 lpCombo228_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_51 : lpChunkValue tenOrbitShape228 lpCombo228_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_52 : lpChunkValue tenOrbitShape228 lpCombo228_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_53 : lpChunkValue tenOrbitShape228 lpCombo228_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_54 : lpChunkValue tenOrbitShape228 lpCombo228_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_55 : lpChunkValue tenOrbitShape228 lpCombo228_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_56 : lpChunkValue tenOrbitShape228 lpCombo228_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_57 : lpChunkValue tenOrbitShape228 lpCombo228_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_58 : lpChunkValue tenOrbitShape228 lpCombo228_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_59 : lpChunkValue tenOrbitShape228 lpCombo228_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_60 : lpChunkValue tenOrbitShape228 lpCombo228_5 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_61 : lpChunkValue tenOrbitShape228 lpCombo228_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_62 : lpChunkValue tenOrbitShape228 lpCombo228_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_5_63 : lpChunkValue tenOrbitShape228 lpCombo228_5 63 = (-24:ℤ) := by decide +kernel
private theorem lpAll228_5 : ∀ j : Fin 64, lpChunkValue tenOrbitShape228 lpCombo228_5 j.val = lpChunkClaim228_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk228_5_0
  · exact lpChunk228_5_1
  · exact lpChunk228_5_2
  · exact lpChunk228_5_3
  · exact lpChunk228_5_4
  · exact lpChunk228_5_5
  · exact lpChunk228_5_6
  · exact lpChunk228_5_7
  · exact lpChunk228_5_8
  · exact lpChunk228_5_9
  · exact lpChunk228_5_10
  · exact lpChunk228_5_11
  · exact lpChunk228_5_12
  · exact lpChunk228_5_13
  · exact lpChunk228_5_14
  · exact lpChunk228_5_15
  · exact lpChunk228_5_16
  · exact lpChunk228_5_17
  · exact lpChunk228_5_18
  · exact lpChunk228_5_19
  · exact lpChunk228_5_20
  · exact lpChunk228_5_21
  · exact lpChunk228_5_22
  · exact lpChunk228_5_23
  · exact lpChunk228_5_24
  · exact lpChunk228_5_25
  · exact lpChunk228_5_26
  · exact lpChunk228_5_27
  · exact lpChunk228_5_28
  · exact lpChunk228_5_29
  · exact lpChunk228_5_30
  · exact lpChunk228_5_31
  · exact lpChunk228_5_32
  · exact lpChunk228_5_33
  · exact lpChunk228_5_34
  · exact lpChunk228_5_35
  · exact lpChunk228_5_36
  · exact lpChunk228_5_37
  · exact lpChunk228_5_38
  · exact lpChunk228_5_39
  · exact lpChunk228_5_40
  · exact lpChunk228_5_41
  · exact lpChunk228_5_42
  · exact lpChunk228_5_43
  · exact lpChunk228_5_44
  · exact lpChunk228_5_45
  · exact lpChunk228_5_46
  · exact lpChunk228_5_47
  · exact lpChunk228_5_48
  · exact lpChunk228_5_49
  · exact lpChunk228_5_50
  · exact lpChunk228_5_51
  · exact lpChunk228_5_52
  · exact lpChunk228_5_53
  · exact lpChunk228_5_54
  · exact lpChunk228_5_55
  · exact lpChunk228_5_56
  · exact lpChunk228_5_57
  · exact lpChunk228_5_58
  · exact lpChunk228_5_59
  · exact lpChunk228_5_60
  · exact lpChunk228_5_61
  · exact lpChunk228_5_62
  · exact lpChunk228_5_63
def lpNode228_5 : ShapeUnsat 10 tenOrbitShape228 lpAssume228_5 := .leaf lpCombo228_5
  (lpPass_from_chunks tenOrbitShape228 (shapeKnown 10 tenOrbitShape228) lpAssume228_5 lpCombo228_5 (fun j => lpChunkClaim228_5[j]!)
    (by decide +kernel) lpAll228_5 (by decide +kernel))

#print axioms lpNode228_5

end UnionClosedBoundary.FiniteMask
