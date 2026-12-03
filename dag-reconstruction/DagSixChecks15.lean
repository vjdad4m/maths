import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_15_00 : ∀ j : Fin 32,Valid (chunkMask 15 0 j) := by decide

theorem cert_15_01 : ∀ j : Fin 32,Valid (chunkMask 15 1 j) := by decide

theorem cert_15_02 : ∀ j : Fin 32,Valid (chunkMask 15 2 j) := by decide

theorem cert_15_03 : ∀ j : Fin 32,Valid (chunkMask 15 3 j) := by decide

theorem cert_15_04 : ∀ j : Fin 32,Valid (chunkMask 15 4 j) := by decide

theorem cert_15_05 : ∀ j : Fin 32,Valid (chunkMask 15 5 j) := by decide

theorem cert_15_06 : ∀ j : Fin 32,Valid (chunkMask 15 6 j) := by decide

theorem cert_15_07 : ∀ j : Fin 32,Valid (chunkMask 15 7 j) := by decide

theorem cert_15_08 : ∀ j : Fin 32,Valid (chunkMask 15 8 j) := by decide

theorem cert_15_09 : ∀ j : Fin 32,Valid (chunkMask 15 9 j) := by decide

theorem cert_15_10 : ∀ j : Fin 32,Valid (chunkMask 15 10 j) := by decide

theorem cert_15_11 : ∀ j : Fin 32,Valid (chunkMask 15 11 j) := by decide

theorem cert_15_12 : ∀ j : Fin 32,Valid (chunkMask 15 12 j) := by decide

theorem cert_15_13 : ∀ j : Fin 32,Valid (chunkMask 15 13 j) := by decide

theorem cert_15_14 : ∀ j : Fin 32,Valid (chunkMask 15 14 j) := by decide

theorem cert_15_15 : ∀ j : Fin 32,Valid (chunkMask 15 15 j) := by decide

theorem checked_15 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 15 i j) := by
  fin_cases i <;> first | exact cert_15_00 | exact cert_15_01 | exact cert_15_02 | exact cert_15_03 | exact cert_15_04 | exact cert_15_05 | exact cert_15_06 | exact cert_15_07 | exact cert_15_08 | exact cert_15_09 | exact cert_15_10 | exact cert_15_11 | exact cert_15_12 | exact cert_15_13 | exact cert_15_14 | exact cert_15_15

end DagSix
