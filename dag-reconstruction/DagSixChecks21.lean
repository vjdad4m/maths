import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_21_00 : ∀ j : Fin 32,Valid (chunkMask 21 0 j) := by decide

theorem cert_21_01 : ∀ j : Fin 32,Valid (chunkMask 21 1 j) := by decide

theorem cert_21_02 : ∀ j : Fin 32,Valid (chunkMask 21 2 j) := by decide

theorem cert_21_03 : ∀ j : Fin 32,Valid (chunkMask 21 3 j) := by decide

theorem cert_21_04 : ∀ j : Fin 32,Valid (chunkMask 21 4 j) := by decide

theorem cert_21_05 : ∀ j : Fin 32,Valid (chunkMask 21 5 j) := by decide

theorem cert_21_06 : ∀ j : Fin 32,Valid (chunkMask 21 6 j) := by decide

theorem cert_21_07 : ∀ j : Fin 32,Valid (chunkMask 21 7 j) := by decide

theorem cert_21_08 : ∀ j : Fin 32,Valid (chunkMask 21 8 j) := by decide

theorem cert_21_09 : ∀ j : Fin 32,Valid (chunkMask 21 9 j) := by decide

theorem cert_21_10 : ∀ j : Fin 32,Valid (chunkMask 21 10 j) := by decide

theorem cert_21_11 : ∀ j : Fin 32,Valid (chunkMask 21 11 j) := by decide

theorem cert_21_12 : ∀ j : Fin 32,Valid (chunkMask 21 12 j) := by decide

theorem cert_21_13 : ∀ j : Fin 32,Valid (chunkMask 21 13 j) := by decide

theorem cert_21_14 : ∀ j : Fin 32,Valid (chunkMask 21 14 j) := by decide

theorem cert_21_15 : ∀ j : Fin 32,Valid (chunkMask 21 15 j) := by decide

theorem checked_21 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 21 i j) := by
  fin_cases i <;> first | exact cert_21_00 | exact cert_21_01 | exact cert_21_02 | exact cert_21_03 | exact cert_21_04 | exact cert_21_05 | exact cert_21_06 | exact cert_21_07 | exact cert_21_08 | exact cert_21_09 | exact cert_21_10 | exact cert_21_11 | exact cert_21_12 | exact cert_21_13 | exact cert_21_14 | exact cert_21_15

end DagSix
