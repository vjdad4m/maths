import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_56_00 : ∀ j : Fin 32,Valid (chunkMask 56 0 j) := by decide

theorem cert_56_01 : ∀ j : Fin 32,Valid (chunkMask 56 1 j) := by decide

theorem cert_56_02 : ∀ j : Fin 32,Valid (chunkMask 56 2 j) := by decide

theorem cert_56_03 : ∀ j : Fin 32,Valid (chunkMask 56 3 j) := by decide

theorem cert_56_04 : ∀ j : Fin 32,Valid (chunkMask 56 4 j) := by decide

theorem cert_56_05 : ∀ j : Fin 32,Valid (chunkMask 56 5 j) := by decide

theorem cert_56_06 : ∀ j : Fin 32,Valid (chunkMask 56 6 j) := by decide

theorem cert_56_07 : ∀ j : Fin 32,Valid (chunkMask 56 7 j) := by decide

theorem cert_56_08 : ∀ j : Fin 32,Valid (chunkMask 56 8 j) := by decide

theorem cert_56_09 : ∀ j : Fin 32,Valid (chunkMask 56 9 j) := by decide

theorem cert_56_10 : ∀ j : Fin 32,Valid (chunkMask 56 10 j) := by decide

theorem cert_56_11 : ∀ j : Fin 32,Valid (chunkMask 56 11 j) := by decide

theorem cert_56_12 : ∀ j : Fin 32,Valid (chunkMask 56 12 j) := by decide

theorem cert_56_13 : ∀ j : Fin 32,Valid (chunkMask 56 13 j) := by decide

theorem cert_56_14 : ∀ j : Fin 32,Valid (chunkMask 56 14 j) := by decide

theorem cert_56_15 : ∀ j : Fin 32,Valid (chunkMask 56 15 j) := by decide

theorem checked_56 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 56 i j) := by
  fin_cases i <;> first | exact cert_56_00 | exact cert_56_01 | exact cert_56_02 | exact cert_56_03 | exact cert_56_04 | exact cert_56_05 | exact cert_56_06 | exact cert_56_07 | exact cert_56_08 | exact cert_56_09 | exact cert_56_10 | exact cert_56_11 | exact cert_56_12 | exact cert_56_13 | exact cert_56_14 | exact cert_56_15

end DagSix
