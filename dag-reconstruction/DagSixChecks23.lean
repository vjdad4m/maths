import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_23_00 : ∀ j : Fin 32,Valid (chunkMask 23 0 j) := by decide

theorem cert_23_01 : ∀ j : Fin 32,Valid (chunkMask 23 1 j) := by decide

theorem cert_23_02 : ∀ j : Fin 32,Valid (chunkMask 23 2 j) := by decide

theorem cert_23_03 : ∀ j : Fin 32,Valid (chunkMask 23 3 j) := by decide

theorem cert_23_04 : ∀ j : Fin 32,Valid (chunkMask 23 4 j) := by decide

theorem cert_23_05 : ∀ j : Fin 32,Valid (chunkMask 23 5 j) := by decide

theorem cert_23_06 : ∀ j : Fin 32,Valid (chunkMask 23 6 j) := by decide

theorem cert_23_07 : ∀ j : Fin 32,Valid (chunkMask 23 7 j) := by decide

theorem cert_23_08 : ∀ j : Fin 32,Valid (chunkMask 23 8 j) := by decide

theorem cert_23_09 : ∀ j : Fin 32,Valid (chunkMask 23 9 j) := by decide

theorem cert_23_10 : ∀ j : Fin 32,Valid (chunkMask 23 10 j) := by decide

theorem cert_23_11 : ∀ j : Fin 32,Valid (chunkMask 23 11 j) := by decide

theorem cert_23_12 : ∀ j : Fin 32,Valid (chunkMask 23 12 j) := by decide

theorem cert_23_13 : ∀ j : Fin 32,Valid (chunkMask 23 13 j) := by decide

theorem cert_23_14 : ∀ j : Fin 32,Valid (chunkMask 23 14 j) := by decide

theorem cert_23_15 : ∀ j : Fin 32,Valid (chunkMask 23 15 j) := by decide

theorem checked_23 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 23 i j) := by
  fin_cases i <;> first | exact cert_23_00 | exact cert_23_01 | exact cert_23_02 | exact cert_23_03 | exact cert_23_04 | exact cert_23_05 | exact cert_23_06 | exact cert_23_07 | exact cert_23_08 | exact cert_23_09 | exact cert_23_10 | exact cert_23_11 | exact cert_23_12 | exact cert_23_13 | exact cert_23_14 | exact cert_23_15

end DagSix
