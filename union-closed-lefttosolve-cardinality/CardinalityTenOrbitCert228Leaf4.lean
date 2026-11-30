import CardinalityTenOrbitCert228Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim228_4 : List ℤ := [0, 0, 0, -2, 0, -2, -2, -10, 0, -2, -2, -11, -1, -9, -11, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -22]
private theorem lpChunk228_4_0 : lpChunkValue tenOrbitShape228 lpCombo228_4 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_1 : lpChunkValue tenOrbitShape228 lpCombo228_4 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_2 : lpChunkValue tenOrbitShape228 lpCombo228_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_3 : lpChunkValue tenOrbitShape228 lpCombo228_4 3 = (-2:ℤ) := by decide +kernel
private theorem lpChunk228_4_4 : lpChunkValue tenOrbitShape228 lpCombo228_4 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_5 : lpChunkValue tenOrbitShape228 lpCombo228_4 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk228_4_6 : lpChunkValue tenOrbitShape228 lpCombo228_4 6 = (-2:ℤ) := by decide +kernel
private theorem lpChunk228_4_7 : lpChunkValue tenOrbitShape228 lpCombo228_4 7 = (-10:ℤ) := by decide +kernel
private theorem lpChunk228_4_8 : lpChunkValue tenOrbitShape228 lpCombo228_4 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_9 : lpChunkValue tenOrbitShape228 lpCombo228_4 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk228_4_10 : lpChunkValue tenOrbitShape228 lpCombo228_4 10 = (-2:ℤ) := by decide +kernel
private theorem lpChunk228_4_11 : lpChunkValue tenOrbitShape228 lpCombo228_4 11 = (-11:ℤ) := by decide +kernel
private theorem lpChunk228_4_12 : lpChunkValue tenOrbitShape228 lpCombo228_4 12 = (-1:ℤ) := by decide +kernel
private theorem lpChunk228_4_13 : lpChunkValue tenOrbitShape228 lpCombo228_4 13 = (-9:ℤ) := by decide +kernel
private theorem lpChunk228_4_14 : lpChunkValue tenOrbitShape228 lpCombo228_4 14 = (-11:ℤ) := by decide +kernel
private theorem lpChunk228_4_15 : lpChunkValue tenOrbitShape228 lpCombo228_4 15 = (-16:ℤ) := by decide +kernel
private theorem lpChunk228_4_16 : lpChunkValue tenOrbitShape228 lpCombo228_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_17 : lpChunkValue tenOrbitShape228 lpCombo228_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_18 : lpChunkValue tenOrbitShape228 lpCombo228_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_19 : lpChunkValue tenOrbitShape228 lpCombo228_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_20 : lpChunkValue tenOrbitShape228 lpCombo228_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_21 : lpChunkValue tenOrbitShape228 lpCombo228_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_22 : lpChunkValue tenOrbitShape228 lpCombo228_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_23 : lpChunkValue tenOrbitShape228 lpCombo228_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_24 : lpChunkValue tenOrbitShape228 lpCombo228_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_25 : lpChunkValue tenOrbitShape228 lpCombo228_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_26 : lpChunkValue tenOrbitShape228 lpCombo228_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_27 : lpChunkValue tenOrbitShape228 lpCombo228_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_28 : lpChunkValue tenOrbitShape228 lpCombo228_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_29 : lpChunkValue tenOrbitShape228 lpCombo228_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_30 : lpChunkValue tenOrbitShape228 lpCombo228_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_31 : lpChunkValue tenOrbitShape228 lpCombo228_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_32 : lpChunkValue tenOrbitShape228 lpCombo228_4 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_33 : lpChunkValue tenOrbitShape228 lpCombo228_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_34 : lpChunkValue tenOrbitShape228 lpCombo228_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_35 : lpChunkValue tenOrbitShape228 lpCombo228_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_36 : lpChunkValue tenOrbitShape228 lpCombo228_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_37 : lpChunkValue tenOrbitShape228 lpCombo228_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_38 : lpChunkValue tenOrbitShape228 lpCombo228_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_39 : lpChunkValue tenOrbitShape228 lpCombo228_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_40 : lpChunkValue tenOrbitShape228 lpCombo228_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_41 : lpChunkValue tenOrbitShape228 lpCombo228_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_42 : lpChunkValue tenOrbitShape228 lpCombo228_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_43 : lpChunkValue tenOrbitShape228 lpCombo228_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_44 : lpChunkValue tenOrbitShape228 lpCombo228_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_45 : lpChunkValue tenOrbitShape228 lpCombo228_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_46 : lpChunkValue tenOrbitShape228 lpCombo228_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_47 : lpChunkValue tenOrbitShape228 lpCombo228_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_48 : lpChunkValue tenOrbitShape228 lpCombo228_4 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_49 : lpChunkValue tenOrbitShape228 lpCombo228_4 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_50 : lpChunkValue tenOrbitShape228 lpCombo228_4 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_51 : lpChunkValue tenOrbitShape228 lpCombo228_4 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_52 : lpChunkValue tenOrbitShape228 lpCombo228_4 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_53 : lpChunkValue tenOrbitShape228 lpCombo228_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_54 : lpChunkValue tenOrbitShape228 lpCombo228_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_55 : lpChunkValue tenOrbitShape228 lpCombo228_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_56 : lpChunkValue tenOrbitShape228 lpCombo228_4 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_57 : lpChunkValue tenOrbitShape228 lpCombo228_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_58 : lpChunkValue tenOrbitShape228 lpCombo228_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_59 : lpChunkValue tenOrbitShape228 lpCombo228_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_60 : lpChunkValue tenOrbitShape228 lpCombo228_4 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_61 : lpChunkValue tenOrbitShape228 lpCombo228_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_62 : lpChunkValue tenOrbitShape228 lpCombo228_4 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_4_63 : lpChunkValue tenOrbitShape228 lpCombo228_4 63 = (-22:ℤ) := by decide +kernel
private theorem lpAll228_4 : ∀ j : Fin 64, lpChunkValue tenOrbitShape228 lpCombo228_4 j.val = lpChunkClaim228_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk228_4_0
  · exact lpChunk228_4_1
  · exact lpChunk228_4_2
  · exact lpChunk228_4_3
  · exact lpChunk228_4_4
  · exact lpChunk228_4_5
  · exact lpChunk228_4_6
  · exact lpChunk228_4_7
  · exact lpChunk228_4_8
  · exact lpChunk228_4_9
  · exact lpChunk228_4_10
  · exact lpChunk228_4_11
  · exact lpChunk228_4_12
  · exact lpChunk228_4_13
  · exact lpChunk228_4_14
  · exact lpChunk228_4_15
  · exact lpChunk228_4_16
  · exact lpChunk228_4_17
  · exact lpChunk228_4_18
  · exact lpChunk228_4_19
  · exact lpChunk228_4_20
  · exact lpChunk228_4_21
  · exact lpChunk228_4_22
  · exact lpChunk228_4_23
  · exact lpChunk228_4_24
  · exact lpChunk228_4_25
  · exact lpChunk228_4_26
  · exact lpChunk228_4_27
  · exact lpChunk228_4_28
  · exact lpChunk228_4_29
  · exact lpChunk228_4_30
  · exact lpChunk228_4_31
  · exact lpChunk228_4_32
  · exact lpChunk228_4_33
  · exact lpChunk228_4_34
  · exact lpChunk228_4_35
  · exact lpChunk228_4_36
  · exact lpChunk228_4_37
  · exact lpChunk228_4_38
  · exact lpChunk228_4_39
  · exact lpChunk228_4_40
  · exact lpChunk228_4_41
  · exact lpChunk228_4_42
  · exact lpChunk228_4_43
  · exact lpChunk228_4_44
  · exact lpChunk228_4_45
  · exact lpChunk228_4_46
  · exact lpChunk228_4_47
  · exact lpChunk228_4_48
  · exact lpChunk228_4_49
  · exact lpChunk228_4_50
  · exact lpChunk228_4_51
  · exact lpChunk228_4_52
  · exact lpChunk228_4_53
  · exact lpChunk228_4_54
  · exact lpChunk228_4_55
  · exact lpChunk228_4_56
  · exact lpChunk228_4_57
  · exact lpChunk228_4_58
  · exact lpChunk228_4_59
  · exact lpChunk228_4_60
  · exact lpChunk228_4_61
  · exact lpChunk228_4_62
  · exact lpChunk228_4_63
def lpNode228_4 : ShapeUnsat 10 tenOrbitShape228 lpAssume228_4 := .leaf lpCombo228_4
  (lpPass_from_chunks tenOrbitShape228 (shapeKnown 10 tenOrbitShape228) lpAssume228_4 lpCombo228_4 (fun j => lpChunkClaim228_4[j]!)
    (by decide +kernel) lpAll228_4 (by decide +kernel))

#print axioms lpNode228_4

end UnionClosedBoundary.FiniteMask
