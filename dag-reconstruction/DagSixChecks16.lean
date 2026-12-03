import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_16_00 : ∀ j : Fin 32,Valid (chunkMask 16 0 j) := by decide

theorem cert_16_01 : ∀ j : Fin 32,Valid (chunkMask 16 1 j) := by decide

theorem cert_16_02 : ∀ j : Fin 32,Valid (chunkMask 16 2 j) := by decide

theorem cert_16_03 : ∀ j : Fin 32,Valid (chunkMask 16 3 j) := by decide

theorem cert_16_04 : ∀ j : Fin 32,Valid (chunkMask 16 4 j) := by decide

theorem cert_16_05 : ∀ j : Fin 32,Valid (chunkMask 16 5 j) := by decide

theorem cert_16_06 : ∀ j : Fin 32,Valid (chunkMask 16 6 j) := by decide

theorem cert_16_07 : ∀ j : Fin 32,Valid (chunkMask 16 7 j) := by decide

theorem cert_16_08 : ∀ j : Fin 32,Valid (chunkMask 16 8 j) := by decide

theorem cert_16_09 : ∀ j : Fin 32,Valid (chunkMask 16 9 j) := by decide

theorem cert_16_10 : ∀ j : Fin 32,Valid (chunkMask 16 10 j) := by decide

theorem cert_16_11 : ∀ j : Fin 32,Valid (chunkMask 16 11 j) := by decide

theorem cert_16_12 : ∀ j : Fin 32,Valid (chunkMask 16 12 j) := by decide

theorem cert_16_13 : ∀ j : Fin 32,Valid (chunkMask 16 13 j) := by decide

theorem cert_16_14 : ∀ j : Fin 32,Valid (chunkMask 16 14 j) := by decide

theorem cert_16_15 : ∀ j : Fin 32,Valid (chunkMask 16 15 j) := by decide

theorem checked_16 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 16 i j) := by
  fin_cases i <;> first | exact cert_16_00 | exact cert_16_01 | exact cert_16_02 | exact cert_16_03 | exact cert_16_04 | exact cert_16_05 | exact cert_16_06 | exact cert_16_07 | exact cert_16_08 | exact cert_16_09 | exact cert_16_10 | exact cert_16_11 | exact cert_16_12 | exact cert_16_13 | exact cert_16_14 | exact cert_16_15

end DagSix
