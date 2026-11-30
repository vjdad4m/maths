import CardinalityTenOrbitCert228Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim228_6 : List ℤ := [0, -2, 0, 0, 0, 0, -1, -2, 0, 0, 0, -4, 0, -2, -13, -11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -1, 0, 0, -4, -1, -4, -1, -10, -24]
private theorem lpChunk228_6_0 : lpChunkValue tenOrbitShape228 lpCombo228_6 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_1 : lpChunkValue tenOrbitShape228 lpCombo228_6 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk228_6_2 : lpChunkValue tenOrbitShape228 lpCombo228_6 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_3 : lpChunkValue tenOrbitShape228 lpCombo228_6 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_4 : lpChunkValue tenOrbitShape228 lpCombo228_6 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_5 : lpChunkValue tenOrbitShape228 lpCombo228_6 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_6 : lpChunkValue tenOrbitShape228 lpCombo228_6 6 = (-1:ℤ) := by decide +kernel
private theorem lpChunk228_6_7 : lpChunkValue tenOrbitShape228 lpCombo228_6 7 = (-2:ℤ) := by decide +kernel
private theorem lpChunk228_6_8 : lpChunkValue tenOrbitShape228 lpCombo228_6 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_9 : lpChunkValue tenOrbitShape228 lpCombo228_6 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_10 : lpChunkValue tenOrbitShape228 lpCombo228_6 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_11 : lpChunkValue tenOrbitShape228 lpCombo228_6 11 = (-4:ℤ) := by decide +kernel
private theorem lpChunk228_6_12 : lpChunkValue tenOrbitShape228 lpCombo228_6 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_13 : lpChunkValue tenOrbitShape228 lpCombo228_6 13 = (-2:ℤ) := by decide +kernel
private theorem lpChunk228_6_14 : lpChunkValue tenOrbitShape228 lpCombo228_6 14 = (-13:ℤ) := by decide +kernel
private theorem lpChunk228_6_15 : lpChunkValue tenOrbitShape228 lpCombo228_6 15 = (-11:ℤ) := by decide +kernel
private theorem lpChunk228_6_16 : lpChunkValue tenOrbitShape228 lpCombo228_6 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_17 : lpChunkValue tenOrbitShape228 lpCombo228_6 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_18 : lpChunkValue tenOrbitShape228 lpCombo228_6 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_19 : lpChunkValue tenOrbitShape228 lpCombo228_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_20 : lpChunkValue tenOrbitShape228 lpCombo228_6 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_21 : lpChunkValue tenOrbitShape228 lpCombo228_6 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_22 : lpChunkValue tenOrbitShape228 lpCombo228_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_23 : lpChunkValue tenOrbitShape228 lpCombo228_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_24 : lpChunkValue tenOrbitShape228 lpCombo228_6 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_25 : lpChunkValue tenOrbitShape228 lpCombo228_6 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_26 : lpChunkValue tenOrbitShape228 lpCombo228_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_27 : lpChunkValue tenOrbitShape228 lpCombo228_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_28 : lpChunkValue tenOrbitShape228 lpCombo228_6 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_29 : lpChunkValue tenOrbitShape228 lpCombo228_6 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_30 : lpChunkValue tenOrbitShape228 lpCombo228_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_31 : lpChunkValue tenOrbitShape228 lpCombo228_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_32 : lpChunkValue tenOrbitShape228 lpCombo228_6 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_33 : lpChunkValue tenOrbitShape228 lpCombo228_6 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_34 : lpChunkValue tenOrbitShape228 lpCombo228_6 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_35 : lpChunkValue tenOrbitShape228 lpCombo228_6 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_36 : lpChunkValue tenOrbitShape228 lpCombo228_6 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_37 : lpChunkValue tenOrbitShape228 lpCombo228_6 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_38 : lpChunkValue tenOrbitShape228 lpCombo228_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_39 : lpChunkValue tenOrbitShape228 lpCombo228_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_40 : lpChunkValue tenOrbitShape228 lpCombo228_6 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_41 : lpChunkValue tenOrbitShape228 lpCombo228_6 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_42 : lpChunkValue tenOrbitShape228 lpCombo228_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_43 : lpChunkValue tenOrbitShape228 lpCombo228_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_44 : lpChunkValue tenOrbitShape228 lpCombo228_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_45 : lpChunkValue tenOrbitShape228 lpCombo228_6 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_46 : lpChunkValue tenOrbitShape228 lpCombo228_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_47 : lpChunkValue tenOrbitShape228 lpCombo228_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_48 : lpChunkValue tenOrbitShape228 lpCombo228_6 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_49 : lpChunkValue tenOrbitShape228 lpCombo228_6 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_50 : lpChunkValue tenOrbitShape228 lpCombo228_6 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_51 : lpChunkValue tenOrbitShape228 lpCombo228_6 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_52 : lpChunkValue tenOrbitShape228 lpCombo228_6 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_53 : lpChunkValue tenOrbitShape228 lpCombo228_6 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_54 : lpChunkValue tenOrbitShape228 lpCombo228_6 54 = (-4:ℤ) := by decide +kernel
private theorem lpChunk228_6_55 : lpChunkValue tenOrbitShape228 lpCombo228_6 55 = (-1:ℤ) := by decide +kernel
private theorem lpChunk228_6_56 : lpChunkValue tenOrbitShape228 lpCombo228_6 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_57 : lpChunkValue tenOrbitShape228 lpCombo228_6 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk228_6_58 : lpChunkValue tenOrbitShape228 lpCombo228_6 58 = (-4:ℤ) := by decide +kernel
private theorem lpChunk228_6_59 : lpChunkValue tenOrbitShape228 lpCombo228_6 59 = (-1:ℤ) := by decide +kernel
private theorem lpChunk228_6_60 : lpChunkValue tenOrbitShape228 lpCombo228_6 60 = (-4:ℤ) := by decide +kernel
private theorem lpChunk228_6_61 : lpChunkValue tenOrbitShape228 lpCombo228_6 61 = (-1:ℤ) := by decide +kernel
private theorem lpChunk228_6_62 : lpChunkValue tenOrbitShape228 lpCombo228_6 62 = (-10:ℤ) := by decide +kernel
private theorem lpChunk228_6_63 : lpChunkValue tenOrbitShape228 lpCombo228_6 63 = (-24:ℤ) := by decide +kernel
private theorem lpAll228_6 : ∀ j : Fin 64, lpChunkValue tenOrbitShape228 lpCombo228_6 j.val = lpChunkClaim228_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk228_6_0
  · exact lpChunk228_6_1
  · exact lpChunk228_6_2
  · exact lpChunk228_6_3
  · exact lpChunk228_6_4
  · exact lpChunk228_6_5
  · exact lpChunk228_6_6
  · exact lpChunk228_6_7
  · exact lpChunk228_6_8
  · exact lpChunk228_6_9
  · exact lpChunk228_6_10
  · exact lpChunk228_6_11
  · exact lpChunk228_6_12
  · exact lpChunk228_6_13
  · exact lpChunk228_6_14
  · exact lpChunk228_6_15
  · exact lpChunk228_6_16
  · exact lpChunk228_6_17
  · exact lpChunk228_6_18
  · exact lpChunk228_6_19
  · exact lpChunk228_6_20
  · exact lpChunk228_6_21
  · exact lpChunk228_6_22
  · exact lpChunk228_6_23
  · exact lpChunk228_6_24
  · exact lpChunk228_6_25
  · exact lpChunk228_6_26
  · exact lpChunk228_6_27
  · exact lpChunk228_6_28
  · exact lpChunk228_6_29
  · exact lpChunk228_6_30
  · exact lpChunk228_6_31
  · exact lpChunk228_6_32
  · exact lpChunk228_6_33
  · exact lpChunk228_6_34
  · exact lpChunk228_6_35
  · exact lpChunk228_6_36
  · exact lpChunk228_6_37
  · exact lpChunk228_6_38
  · exact lpChunk228_6_39
  · exact lpChunk228_6_40
  · exact lpChunk228_6_41
  · exact lpChunk228_6_42
  · exact lpChunk228_6_43
  · exact lpChunk228_6_44
  · exact lpChunk228_6_45
  · exact lpChunk228_6_46
  · exact lpChunk228_6_47
  · exact lpChunk228_6_48
  · exact lpChunk228_6_49
  · exact lpChunk228_6_50
  · exact lpChunk228_6_51
  · exact lpChunk228_6_52
  · exact lpChunk228_6_53
  · exact lpChunk228_6_54
  · exact lpChunk228_6_55
  · exact lpChunk228_6_56
  · exact lpChunk228_6_57
  · exact lpChunk228_6_58
  · exact lpChunk228_6_59
  · exact lpChunk228_6_60
  · exact lpChunk228_6_61
  · exact lpChunk228_6_62
  · exact lpChunk228_6_63
def lpNode228_6 : ShapeUnsat 10 tenOrbitShape228 lpAssume228_6 := .leaf lpCombo228_6
  (lpPass_from_chunks tenOrbitShape228 (shapeKnown 10 tenOrbitShape228) lpAssume228_6 lpCombo228_6 (fun j => lpChunkClaim228_6[j]!)
    (by decide +kernel) lpAll228_6 (by decide +kernel))

#print axioms lpNode228_6

end UnionClosedBoundary.FiniteMask
