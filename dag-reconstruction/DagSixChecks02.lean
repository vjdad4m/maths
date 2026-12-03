import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_02_00 : ∀ j : Fin 32,Valid (chunkMask 2 0 j) := by decide

theorem cert_02_01 : ∀ j : Fin 32,Valid (chunkMask 2 1 j) := by decide

theorem cert_02_02 : ∀ j : Fin 32,Valid (chunkMask 2 2 j) := by decide

theorem cert_02_03 : ∀ j : Fin 32,Valid (chunkMask 2 3 j) := by decide

theorem cert_02_04 : ∀ j : Fin 32,Valid (chunkMask 2 4 j) := by decide

theorem cert_02_05 : ∀ j : Fin 32,Valid (chunkMask 2 5 j) := by decide

theorem cert_02_06 : ∀ j : Fin 32,Valid (chunkMask 2 6 j) := by decide

theorem cert_02_07 : ∀ j : Fin 32,Valid (chunkMask 2 7 j) := by decide

theorem cert_02_08 : ∀ j : Fin 32,Valid (chunkMask 2 8 j) := by decide

theorem cert_02_09 : ∀ j : Fin 32,Valid (chunkMask 2 9 j) := by decide

theorem cert_02_10 : ∀ j : Fin 32,Valid (chunkMask 2 10 j) := by decide

theorem cert_02_11 : ∀ j : Fin 32,Valid (chunkMask 2 11 j) := by decide

theorem cert_02_12 : ∀ j : Fin 32,Valid (chunkMask 2 12 j) := by decide

theorem cert_02_13 : ∀ j : Fin 32,Valid (chunkMask 2 13 j) := by decide

theorem cert_02_14 : ∀ j : Fin 32,Valid (chunkMask 2 14 j) := by decide

theorem cert_02_15 : ∀ j : Fin 32,Valid (chunkMask 2 15 j) := by decide

theorem checked_02 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 2 i j) := by
  fin_cases i <;> first | exact cert_02_00 | exact cert_02_01 | exact cert_02_02 | exact cert_02_03 | exact cert_02_04 | exact cert_02_05 | exact cert_02_06 | exact cert_02_07 | exact cert_02_08 | exact cert_02_09 | exact cert_02_10 | exact cert_02_11 | exact cert_02_12 | exact cert_02_13 | exact cert_02_14 | exact cert_02_15

end DagSix
