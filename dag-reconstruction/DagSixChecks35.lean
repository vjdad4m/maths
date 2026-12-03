import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_35_00 : ∀ j : Fin 32,Valid (chunkMask 35 0 j) := by decide

theorem cert_35_01 : ∀ j : Fin 32,Valid (chunkMask 35 1 j) := by decide

theorem cert_35_02 : ∀ j : Fin 32,Valid (chunkMask 35 2 j) := by decide

theorem cert_35_03 : ∀ j : Fin 32,Valid (chunkMask 35 3 j) := by decide

theorem cert_35_04 : ∀ j : Fin 32,Valid (chunkMask 35 4 j) := by decide

theorem cert_35_05 : ∀ j : Fin 32,Valid (chunkMask 35 5 j) := by decide

theorem cert_35_06 : ∀ j : Fin 32,Valid (chunkMask 35 6 j) := by decide

theorem cert_35_07 : ∀ j : Fin 32,Valid (chunkMask 35 7 j) := by decide

theorem cert_35_08 : ∀ j : Fin 32,Valid (chunkMask 35 8 j) := by decide

theorem cert_35_09 : ∀ j : Fin 32,Valid (chunkMask 35 9 j) := by decide

theorem cert_35_10 : ∀ j : Fin 32,Valid (chunkMask 35 10 j) := by decide

theorem cert_35_11 : ∀ j : Fin 32,Valid (chunkMask 35 11 j) := by decide

theorem cert_35_12 : ∀ j : Fin 32,Valid (chunkMask 35 12 j) := by decide

theorem cert_35_13 : ∀ j : Fin 32,Valid (chunkMask 35 13 j) := by decide

theorem cert_35_14 : ∀ j : Fin 32,Valid (chunkMask 35 14 j) := by decide

theorem cert_35_15 : ∀ j : Fin 32,Valid (chunkMask 35 15 j) := by decide

theorem checked_35 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 35 i j) := by
  fin_cases i <;> first | exact cert_35_00 | exact cert_35_01 | exact cert_35_02 | exact cert_35_03 | exact cert_35_04 | exact cert_35_05 | exact cert_35_06 | exact cert_35_07 | exact cert_35_08 | exact cert_35_09 | exact cert_35_10 | exact cert_35_11 | exact cert_35_12 | exact cert_35_13 | exact cert_35_14 | exact cert_35_15

end DagSix
