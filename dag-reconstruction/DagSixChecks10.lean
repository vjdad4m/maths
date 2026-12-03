import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_10_00 : ∀ j : Fin 32,Valid (chunkMask 10 0 j) := by decide

theorem cert_10_01 : ∀ j : Fin 32,Valid (chunkMask 10 1 j) := by decide

theorem cert_10_02 : ∀ j : Fin 32,Valid (chunkMask 10 2 j) := by decide

theorem cert_10_03 : ∀ j : Fin 32,Valid (chunkMask 10 3 j) := by decide

theorem cert_10_04 : ∀ j : Fin 32,Valid (chunkMask 10 4 j) := by decide

theorem cert_10_05 : ∀ j : Fin 32,Valid (chunkMask 10 5 j) := by decide

theorem cert_10_06 : ∀ j : Fin 32,Valid (chunkMask 10 6 j) := by decide

theorem cert_10_07 : ∀ j : Fin 32,Valid (chunkMask 10 7 j) := by decide

theorem cert_10_08 : ∀ j : Fin 32,Valid (chunkMask 10 8 j) := by decide

theorem cert_10_09 : ∀ j : Fin 32,Valid (chunkMask 10 9 j) := by decide

theorem cert_10_10 : ∀ j : Fin 32,Valid (chunkMask 10 10 j) := by decide

theorem cert_10_11 : ∀ j : Fin 32,Valid (chunkMask 10 11 j) := by decide

theorem cert_10_12 : ∀ j : Fin 32,Valid (chunkMask 10 12 j) := by decide

theorem cert_10_13 : ∀ j : Fin 32,Valid (chunkMask 10 13 j) := by decide

theorem cert_10_14 : ∀ j : Fin 32,Valid (chunkMask 10 14 j) := by decide

theorem cert_10_15 : ∀ j : Fin 32,Valid (chunkMask 10 15 j) := by decide

theorem checked_10 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 10 i j) := by
  fin_cases i <;> first | exact cert_10_00 | exact cert_10_01 | exact cert_10_02 | exact cert_10_03 | exact cert_10_04 | exact cert_10_05 | exact cert_10_06 | exact cert_10_07 | exact cert_10_08 | exact cert_10_09 | exact cert_10_10 | exact cert_10_11 | exact cert_10_12 | exact cert_10_13 | exact cert_10_14 | exact cert_10_15

end DagSix
