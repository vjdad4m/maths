import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_33_00 : ∀ j : Fin 32,Valid (chunkMask 33 0 j) := by decide

theorem cert_33_01 : ∀ j : Fin 32,Valid (chunkMask 33 1 j) := by decide

theorem cert_33_02 : ∀ j : Fin 32,Valid (chunkMask 33 2 j) := by decide

theorem cert_33_03 : ∀ j : Fin 32,Valid (chunkMask 33 3 j) := by decide

theorem cert_33_04 : ∀ j : Fin 32,Valid (chunkMask 33 4 j) := by decide

theorem cert_33_05 : ∀ j : Fin 32,Valid (chunkMask 33 5 j) := by decide

theorem cert_33_06 : ∀ j : Fin 32,Valid (chunkMask 33 6 j) := by decide

theorem cert_33_07 : ∀ j : Fin 32,Valid (chunkMask 33 7 j) := by decide

theorem cert_33_08 : ∀ j : Fin 32,Valid (chunkMask 33 8 j) := by decide

theorem cert_33_09 : ∀ j : Fin 32,Valid (chunkMask 33 9 j) := by decide

theorem cert_33_10 : ∀ j : Fin 32,Valid (chunkMask 33 10 j) := by decide

theorem cert_33_11 : ∀ j : Fin 32,Valid (chunkMask 33 11 j) := by decide

theorem cert_33_12 : ∀ j : Fin 32,Valid (chunkMask 33 12 j) := by decide

theorem cert_33_13 : ∀ j : Fin 32,Valid (chunkMask 33 13 j) := by decide

theorem cert_33_14 : ∀ j : Fin 32,Valid (chunkMask 33 14 j) := by decide

theorem cert_33_15 : ∀ j : Fin 32,Valid (chunkMask 33 15 j) := by decide

theorem checked_33 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 33 i j) := by
  fin_cases i <;> first | exact cert_33_00 | exact cert_33_01 | exact cert_33_02 | exact cert_33_03 | exact cert_33_04 | exact cert_33_05 | exact cert_33_06 | exact cert_33_07 | exact cert_33_08 | exact cert_33_09 | exact cert_33_10 | exact cert_33_11 | exact cert_33_12 | exact cert_33_13 | exact cert_33_14 | exact cert_33_15

end DagSix
