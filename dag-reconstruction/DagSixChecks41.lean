import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_41_00 : ∀ j : Fin 32,Valid (chunkMask 41 0 j) := by decide

theorem cert_41_01 : ∀ j : Fin 32,Valid (chunkMask 41 1 j) := by decide

theorem cert_41_02 : ∀ j : Fin 32,Valid (chunkMask 41 2 j) := by decide

theorem cert_41_03 : ∀ j : Fin 32,Valid (chunkMask 41 3 j) := by decide

theorem cert_41_04 : ∀ j : Fin 32,Valid (chunkMask 41 4 j) := by decide

theorem cert_41_05 : ∀ j : Fin 32,Valid (chunkMask 41 5 j) := by decide

theorem cert_41_06 : ∀ j : Fin 32,Valid (chunkMask 41 6 j) := by decide

theorem cert_41_07 : ∀ j : Fin 32,Valid (chunkMask 41 7 j) := by decide

theorem cert_41_08 : ∀ j : Fin 32,Valid (chunkMask 41 8 j) := by decide

theorem cert_41_09 : ∀ j : Fin 32,Valid (chunkMask 41 9 j) := by decide

theorem cert_41_10 : ∀ j : Fin 32,Valid (chunkMask 41 10 j) := by decide

theorem cert_41_11 : ∀ j : Fin 32,Valid (chunkMask 41 11 j) := by decide

theorem cert_41_12 : ∀ j : Fin 32,Valid (chunkMask 41 12 j) := by decide

theorem cert_41_13 : ∀ j : Fin 32,Valid (chunkMask 41 13 j) := by decide

theorem cert_41_14 : ∀ j : Fin 32,Valid (chunkMask 41 14 j) := by decide

theorem cert_41_15 : ∀ j : Fin 32,Valid (chunkMask 41 15 j) := by decide

theorem checked_41 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 41 i j) := by
  fin_cases i <;> first | exact cert_41_00 | exact cert_41_01 | exact cert_41_02 | exact cert_41_03 | exact cert_41_04 | exact cert_41_05 | exact cert_41_06 | exact cert_41_07 | exact cert_41_08 | exact cert_41_09 | exact cert_41_10 | exact cert_41_11 | exact cert_41_12 | exact cert_41_13 | exact cert_41_14 | exact cert_41_15

end DagSix
