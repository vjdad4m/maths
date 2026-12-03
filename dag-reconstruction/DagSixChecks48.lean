import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_48_00 : ∀ j : Fin 32,Valid (chunkMask 48 0 j) := by decide

theorem cert_48_01 : ∀ j : Fin 32,Valid (chunkMask 48 1 j) := by decide

theorem cert_48_02 : ∀ j : Fin 32,Valid (chunkMask 48 2 j) := by decide

theorem cert_48_03 : ∀ j : Fin 32,Valid (chunkMask 48 3 j) := by decide

theorem cert_48_04 : ∀ j : Fin 32,Valid (chunkMask 48 4 j) := by decide

theorem cert_48_05 : ∀ j : Fin 32,Valid (chunkMask 48 5 j) := by decide

theorem cert_48_06 : ∀ j : Fin 32,Valid (chunkMask 48 6 j) := by decide

theorem cert_48_07 : ∀ j : Fin 32,Valid (chunkMask 48 7 j) := by decide

theorem cert_48_08 : ∀ j : Fin 32,Valid (chunkMask 48 8 j) := by decide

theorem cert_48_09 : ∀ j : Fin 32,Valid (chunkMask 48 9 j) := by decide

theorem cert_48_10 : ∀ j : Fin 32,Valid (chunkMask 48 10 j) := by decide

theorem cert_48_11 : ∀ j : Fin 32,Valid (chunkMask 48 11 j) := by decide

theorem cert_48_12 : ∀ j : Fin 32,Valid (chunkMask 48 12 j) := by decide

theorem cert_48_13 : ∀ j : Fin 32,Valid (chunkMask 48 13 j) := by decide

theorem cert_48_14 : ∀ j : Fin 32,Valid (chunkMask 48 14 j) := by decide

theorem cert_48_15 : ∀ j : Fin 32,Valid (chunkMask 48 15 j) := by decide

theorem checked_48 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 48 i j) := by
  fin_cases i <;> first | exact cert_48_00 | exact cert_48_01 | exact cert_48_02 | exact cert_48_03 | exact cert_48_04 | exact cert_48_05 | exact cert_48_06 | exact cert_48_07 | exact cert_48_08 | exact cert_48_09 | exact cert_48_10 | exact cert_48_11 | exact cert_48_12 | exact cert_48_13 | exact cert_48_14 | exact cert_48_15

end DagSix
