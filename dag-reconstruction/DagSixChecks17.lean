import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_17_00 : ∀ j : Fin 32,Valid (chunkMask 17 0 j) := by decide

theorem cert_17_01 : ∀ j : Fin 32,Valid (chunkMask 17 1 j) := by decide

theorem cert_17_02 : ∀ j : Fin 32,Valid (chunkMask 17 2 j) := by decide

theorem cert_17_03 : ∀ j : Fin 32,Valid (chunkMask 17 3 j) := by decide

theorem cert_17_04 : ∀ j : Fin 32,Valid (chunkMask 17 4 j) := by decide

theorem cert_17_05 : ∀ j : Fin 32,Valid (chunkMask 17 5 j) := by decide

theorem cert_17_06 : ∀ j : Fin 32,Valid (chunkMask 17 6 j) := by decide

theorem cert_17_07 : ∀ j : Fin 32,Valid (chunkMask 17 7 j) := by decide

theorem cert_17_08 : ∀ j : Fin 32,Valid (chunkMask 17 8 j) := by decide

theorem cert_17_09 : ∀ j : Fin 32,Valid (chunkMask 17 9 j) := by decide

theorem cert_17_10 : ∀ j : Fin 32,Valid (chunkMask 17 10 j) := by decide

theorem cert_17_11 : ∀ j : Fin 32,Valid (chunkMask 17 11 j) := by decide

theorem cert_17_12 : ∀ j : Fin 32,Valid (chunkMask 17 12 j) := by decide

theorem cert_17_13 : ∀ j : Fin 32,Valid (chunkMask 17 13 j) := by decide

theorem cert_17_14 : ∀ j : Fin 32,Valid (chunkMask 17 14 j) := by decide

theorem cert_17_15 : ∀ j : Fin 32,Valid (chunkMask 17 15 j) := by decide

theorem checked_17 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 17 i j) := by
  fin_cases i <;> first | exact cert_17_00 | exact cert_17_01 | exact cert_17_02 | exact cert_17_03 | exact cert_17_04 | exact cert_17_05 | exact cert_17_06 | exact cert_17_07 | exact cert_17_08 | exact cert_17_09 | exact cert_17_10 | exact cert_17_11 | exact cert_17_12 | exact cert_17_13 | exact cert_17_14 | exact cert_17_15

end DagSix
