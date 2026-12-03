import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_20_00 : ∀ j : Fin 32,Valid (chunkMask 20 0 j) := by decide

theorem cert_20_01 : ∀ j : Fin 32,Valid (chunkMask 20 1 j) := by decide

theorem cert_20_02 : ∀ j : Fin 32,Valid (chunkMask 20 2 j) := by decide

theorem cert_20_03 : ∀ j : Fin 32,Valid (chunkMask 20 3 j) := by decide

theorem cert_20_04 : ∀ j : Fin 32,Valid (chunkMask 20 4 j) := by decide

theorem cert_20_05 : ∀ j : Fin 32,Valid (chunkMask 20 5 j) := by decide

theorem cert_20_06 : ∀ j : Fin 32,Valid (chunkMask 20 6 j) := by decide

theorem cert_20_07 : ∀ j : Fin 32,Valid (chunkMask 20 7 j) := by decide

theorem cert_20_08 : ∀ j : Fin 32,Valid (chunkMask 20 8 j) := by decide

theorem cert_20_09 : ∀ j : Fin 32,Valid (chunkMask 20 9 j) := by decide

theorem cert_20_10 : ∀ j : Fin 32,Valid (chunkMask 20 10 j) := by decide

theorem cert_20_11 : ∀ j : Fin 32,Valid (chunkMask 20 11 j) := by decide

theorem cert_20_12 : ∀ j : Fin 32,Valid (chunkMask 20 12 j) := by decide

theorem cert_20_13 : ∀ j : Fin 32,Valid (chunkMask 20 13 j) := by decide

theorem cert_20_14 : ∀ j : Fin 32,Valid (chunkMask 20 14 j) := by decide

theorem cert_20_15 : ∀ j : Fin 32,Valid (chunkMask 20 15 j) := by decide

theorem checked_20 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 20 i j) := by
  fin_cases i <;> first | exact cert_20_00 | exact cert_20_01 | exact cert_20_02 | exact cert_20_03 | exact cert_20_04 | exact cert_20_05 | exact cert_20_06 | exact cert_20_07 | exact cert_20_08 | exact cert_20_09 | exact cert_20_10 | exact cert_20_11 | exact cert_20_12 | exact cert_20_13 | exact cert_20_14 | exact cert_20_15

end DagSix
