import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_25_00 : ∀ j : Fin 32,Valid (chunkMask 25 0 j) := by decide

theorem cert_25_01 : ∀ j : Fin 32,Valid (chunkMask 25 1 j) := by decide

theorem cert_25_02 : ∀ j : Fin 32,Valid (chunkMask 25 2 j) := by decide

theorem cert_25_03 : ∀ j : Fin 32,Valid (chunkMask 25 3 j) := by decide

theorem cert_25_04 : ∀ j : Fin 32,Valid (chunkMask 25 4 j) := by decide

theorem cert_25_05 : ∀ j : Fin 32,Valid (chunkMask 25 5 j) := by decide

theorem cert_25_06 : ∀ j : Fin 32,Valid (chunkMask 25 6 j) := by decide

theorem cert_25_07 : ∀ j : Fin 32,Valid (chunkMask 25 7 j) := by decide

theorem cert_25_08 : ∀ j : Fin 32,Valid (chunkMask 25 8 j) := by decide

theorem cert_25_09 : ∀ j : Fin 32,Valid (chunkMask 25 9 j) := by decide

theorem cert_25_10 : ∀ j : Fin 32,Valid (chunkMask 25 10 j) := by decide

theorem cert_25_11 : ∀ j : Fin 32,Valid (chunkMask 25 11 j) := by decide

theorem cert_25_12 : ∀ j : Fin 32,Valid (chunkMask 25 12 j) := by decide

theorem cert_25_13 : ∀ j : Fin 32,Valid (chunkMask 25 13 j) := by decide

theorem cert_25_14 : ∀ j : Fin 32,Valid (chunkMask 25 14 j) := by decide

theorem cert_25_15 : ∀ j : Fin 32,Valid (chunkMask 25 15 j) := by decide

theorem checked_25 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 25 i j) := by
  fin_cases i <;> first | exact cert_25_00 | exact cert_25_01 | exact cert_25_02 | exact cert_25_03 | exact cert_25_04 | exact cert_25_05 | exact cert_25_06 | exact cert_25_07 | exact cert_25_08 | exact cert_25_09 | exact cert_25_10 | exact cert_25_11 | exact cert_25_12 | exact cert_25_13 | exact cert_25_14 | exact cert_25_15

end DagSix
