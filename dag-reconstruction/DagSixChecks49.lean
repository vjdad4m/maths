import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_49_00 : ∀ j : Fin 32,Valid (chunkMask 49 0 j) := by decide

theorem cert_49_01 : ∀ j : Fin 32,Valid (chunkMask 49 1 j) := by decide

theorem cert_49_02 : ∀ j : Fin 32,Valid (chunkMask 49 2 j) := by decide

theorem cert_49_03 : ∀ j : Fin 32,Valid (chunkMask 49 3 j) := by decide

theorem cert_49_04 : ∀ j : Fin 32,Valid (chunkMask 49 4 j) := by decide

theorem cert_49_05 : ∀ j : Fin 32,Valid (chunkMask 49 5 j) := by decide

theorem cert_49_06 : ∀ j : Fin 32,Valid (chunkMask 49 6 j) := by decide

theorem cert_49_07 : ∀ j : Fin 32,Valid (chunkMask 49 7 j) := by decide

theorem cert_49_08 : ∀ j : Fin 32,Valid (chunkMask 49 8 j) := by decide

theorem cert_49_09 : ∀ j : Fin 32,Valid (chunkMask 49 9 j) := by decide

theorem cert_49_10 : ∀ j : Fin 32,Valid (chunkMask 49 10 j) := by decide

theorem cert_49_11 : ∀ j : Fin 32,Valid (chunkMask 49 11 j) := by decide

theorem cert_49_12 : ∀ j : Fin 32,Valid (chunkMask 49 12 j) := by decide

theorem cert_49_13 : ∀ j : Fin 32,Valid (chunkMask 49 13 j) := by decide

theorem cert_49_14 : ∀ j : Fin 32,Valid (chunkMask 49 14 j) := by decide

theorem cert_49_15 : ∀ j : Fin 32,Valid (chunkMask 49 15 j) := by decide

theorem checked_49 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 49 i j) := by
  fin_cases i <;> first | exact cert_49_00 | exact cert_49_01 | exact cert_49_02 | exact cert_49_03 | exact cert_49_04 | exact cert_49_05 | exact cert_49_06 | exact cert_49_07 | exact cert_49_08 | exact cert_49_09 | exact cert_49_10 | exact cert_49_11 | exact cert_49_12 | exact cert_49_13 | exact cert_49_14 | exact cert_49_15

end DagSix
