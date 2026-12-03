import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_13_00 : ∀ j : Fin 32,Valid (chunkMask 13 0 j) := by decide

theorem cert_13_01 : ∀ j : Fin 32,Valid (chunkMask 13 1 j) := by decide

theorem cert_13_02 : ∀ j : Fin 32,Valid (chunkMask 13 2 j) := by decide

theorem cert_13_03 : ∀ j : Fin 32,Valid (chunkMask 13 3 j) := by decide

theorem cert_13_04 : ∀ j : Fin 32,Valid (chunkMask 13 4 j) := by decide

theorem cert_13_05 : ∀ j : Fin 32,Valid (chunkMask 13 5 j) := by decide

theorem cert_13_06 : ∀ j : Fin 32,Valid (chunkMask 13 6 j) := by decide

theorem cert_13_07 : ∀ j : Fin 32,Valid (chunkMask 13 7 j) := by decide

theorem cert_13_08 : ∀ j : Fin 32,Valid (chunkMask 13 8 j) := by decide

theorem cert_13_09 : ∀ j : Fin 32,Valid (chunkMask 13 9 j) := by decide

theorem cert_13_10 : ∀ j : Fin 32,Valid (chunkMask 13 10 j) := by decide

theorem cert_13_11 : ∀ j : Fin 32,Valid (chunkMask 13 11 j) := by decide

theorem cert_13_12 : ∀ j : Fin 32,Valid (chunkMask 13 12 j) := by decide

theorem cert_13_13 : ∀ j : Fin 32,Valid (chunkMask 13 13 j) := by decide

theorem cert_13_14 : ∀ j : Fin 32,Valid (chunkMask 13 14 j) := by decide

theorem cert_13_15 : ∀ j : Fin 32,Valid (chunkMask 13 15 j) := by decide

theorem checked_13 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 13 i j) := by
  fin_cases i <;> first | exact cert_13_00 | exact cert_13_01 | exact cert_13_02 | exact cert_13_03 | exact cert_13_04 | exact cert_13_05 | exact cert_13_06 | exact cert_13_07 | exact cert_13_08 | exact cert_13_09 | exact cert_13_10 | exact cert_13_11 | exact cert_13_12 | exact cert_13_13 | exact cert_13_14 | exact cert_13_15

end DagSix
