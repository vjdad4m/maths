import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_26_00 : ∀ j : Fin 32,Valid (chunkMask 26 0 j) := by decide

theorem cert_26_01 : ∀ j : Fin 32,Valid (chunkMask 26 1 j) := by decide

theorem cert_26_02 : ∀ j : Fin 32,Valid (chunkMask 26 2 j) := by decide

theorem cert_26_03 : ∀ j : Fin 32,Valid (chunkMask 26 3 j) := by decide

theorem cert_26_04 : ∀ j : Fin 32,Valid (chunkMask 26 4 j) := by decide

theorem cert_26_05 : ∀ j : Fin 32,Valid (chunkMask 26 5 j) := by decide

theorem cert_26_06 : ∀ j : Fin 32,Valid (chunkMask 26 6 j) := by decide

theorem cert_26_07 : ∀ j : Fin 32,Valid (chunkMask 26 7 j) := by decide

theorem cert_26_08 : ∀ j : Fin 32,Valid (chunkMask 26 8 j) := by decide

theorem cert_26_09 : ∀ j : Fin 32,Valid (chunkMask 26 9 j) := by decide

theorem cert_26_10 : ∀ j : Fin 32,Valid (chunkMask 26 10 j) := by decide

theorem cert_26_11 : ∀ j : Fin 32,Valid (chunkMask 26 11 j) := by decide

theorem cert_26_12 : ∀ j : Fin 32,Valid (chunkMask 26 12 j) := by decide

theorem cert_26_13 : ∀ j : Fin 32,Valid (chunkMask 26 13 j) := by decide

theorem cert_26_14 : ∀ j : Fin 32,Valid (chunkMask 26 14 j) := by decide

theorem cert_26_15 : ∀ j : Fin 32,Valid (chunkMask 26 15 j) := by decide

theorem checked_26 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 26 i j) := by
  fin_cases i <;> first | exact cert_26_00 | exact cert_26_01 | exact cert_26_02 | exact cert_26_03 | exact cert_26_04 | exact cert_26_05 | exact cert_26_06 | exact cert_26_07 | exact cert_26_08 | exact cert_26_09 | exact cert_26_10 | exact cert_26_11 | exact cert_26_12 | exact cert_26_13 | exact cert_26_14 | exact cert_26_15

end DagSix
