import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_00_00 : ∀ j : Fin 32,Valid (chunkMask 0 0 j) := by decide

theorem cert_00_01 : ∀ j : Fin 32,Valid (chunkMask 0 1 j) := by decide

theorem cert_00_02 : ∀ j : Fin 32,Valid (chunkMask 0 2 j) := by decide

theorem cert_00_03 : ∀ j : Fin 32,Valid (chunkMask 0 3 j) := by decide

theorem cert_00_04 : ∀ j : Fin 32,Valid (chunkMask 0 4 j) := by decide

theorem cert_00_05 : ∀ j : Fin 32,Valid (chunkMask 0 5 j) := by decide

theorem cert_00_06 : ∀ j : Fin 32,Valid (chunkMask 0 6 j) := by decide

theorem cert_00_07 : ∀ j : Fin 32,Valid (chunkMask 0 7 j) := by decide

theorem cert_00_08 : ∀ j : Fin 32,Valid (chunkMask 0 8 j) := by decide

theorem cert_00_09 : ∀ j : Fin 32,Valid (chunkMask 0 9 j) := by decide

theorem cert_00_10 : ∀ j : Fin 32,Valid (chunkMask 0 10 j) := by decide

theorem cert_00_11 : ∀ j : Fin 32,Valid (chunkMask 0 11 j) := by decide

theorem cert_00_12 : ∀ j : Fin 32,Valid (chunkMask 0 12 j) := by decide

theorem cert_00_13 : ∀ j : Fin 32,Valid (chunkMask 0 13 j) := by decide

theorem cert_00_14 : ∀ j : Fin 32,Valid (chunkMask 0 14 j) := by decide

theorem cert_00_15 : ∀ j : Fin 32,Valid (chunkMask 0 15 j) := by decide

theorem checked_00 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 0 i j) := by
  fin_cases i <;> first | exact cert_00_00 | exact cert_00_01 | exact cert_00_02 | exact cert_00_03 | exact cert_00_04 | exact cert_00_05 | exact cert_00_06 | exact cert_00_07 | exact cert_00_08 | exact cert_00_09 | exact cert_00_10 | exact cert_00_11 | exact cert_00_12 | exact cert_00_13 | exact cert_00_14 | exact cert_00_15

end DagSix
