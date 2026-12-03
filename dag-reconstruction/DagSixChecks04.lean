import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_04_00 : ∀ j : Fin 32,Valid (chunkMask 4 0 j) := by decide

theorem cert_04_01 : ∀ j : Fin 32,Valid (chunkMask 4 1 j) := by decide

theorem cert_04_02 : ∀ j : Fin 32,Valid (chunkMask 4 2 j) := by decide

theorem cert_04_03 : ∀ j : Fin 32,Valid (chunkMask 4 3 j) := by decide

theorem cert_04_04 : ∀ j : Fin 32,Valid (chunkMask 4 4 j) := by decide

theorem cert_04_05 : ∀ j : Fin 32,Valid (chunkMask 4 5 j) := by decide

theorem cert_04_06 : ∀ j : Fin 32,Valid (chunkMask 4 6 j) := by decide

theorem cert_04_07 : ∀ j : Fin 32,Valid (chunkMask 4 7 j) := by decide

theorem cert_04_08 : ∀ j : Fin 32,Valid (chunkMask 4 8 j) := by decide

theorem cert_04_09 : ∀ j : Fin 32,Valid (chunkMask 4 9 j) := by decide

theorem cert_04_10 : ∀ j : Fin 32,Valid (chunkMask 4 10 j) := by decide

theorem cert_04_11 : ∀ j : Fin 32,Valid (chunkMask 4 11 j) := by decide

theorem cert_04_12 : ∀ j : Fin 32,Valid (chunkMask 4 12 j) := by decide

theorem cert_04_13 : ∀ j : Fin 32,Valid (chunkMask 4 13 j) := by decide

theorem cert_04_14 : ∀ j : Fin 32,Valid (chunkMask 4 14 j) := by decide

theorem cert_04_15 : ∀ j : Fin 32,Valid (chunkMask 4 15 j) := by decide

theorem checked_04 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 4 i j) := by
  fin_cases i <;> first | exact cert_04_00 | exact cert_04_01 | exact cert_04_02 | exact cert_04_03 | exact cert_04_04 | exact cert_04_05 | exact cert_04_06 | exact cert_04_07 | exact cert_04_08 | exact cert_04_09 | exact cert_04_10 | exact cert_04_11 | exact cert_04_12 | exact cert_04_13 | exact cert_04_14 | exact cert_04_15

end DagSix
