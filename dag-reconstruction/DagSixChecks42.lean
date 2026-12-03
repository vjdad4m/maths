import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_42_00 : ∀ j : Fin 32,Valid (chunkMask 42 0 j) := by decide

theorem cert_42_01 : ∀ j : Fin 32,Valid (chunkMask 42 1 j) := by decide

theorem cert_42_02 : ∀ j : Fin 32,Valid (chunkMask 42 2 j) := by decide

theorem cert_42_03 : ∀ j : Fin 32,Valid (chunkMask 42 3 j) := by decide

theorem cert_42_04 : ∀ j : Fin 32,Valid (chunkMask 42 4 j) := by decide

theorem cert_42_05 : ∀ j : Fin 32,Valid (chunkMask 42 5 j) := by decide

theorem cert_42_06 : ∀ j : Fin 32,Valid (chunkMask 42 6 j) := by decide

theorem cert_42_07 : ∀ j : Fin 32,Valid (chunkMask 42 7 j) := by decide

theorem cert_42_08 : ∀ j : Fin 32,Valid (chunkMask 42 8 j) := by decide

theorem cert_42_09 : ∀ j : Fin 32,Valid (chunkMask 42 9 j) := by decide

theorem cert_42_10 : ∀ j : Fin 32,Valid (chunkMask 42 10 j) := by decide

theorem cert_42_11 : ∀ j : Fin 32,Valid (chunkMask 42 11 j) := by decide

theorem cert_42_12 : ∀ j : Fin 32,Valid (chunkMask 42 12 j) := by decide

theorem cert_42_13 : ∀ j : Fin 32,Valid (chunkMask 42 13 j) := by decide

theorem cert_42_14 : ∀ j : Fin 32,Valid (chunkMask 42 14 j) := by decide

theorem cert_42_15 : ∀ j : Fin 32,Valid (chunkMask 42 15 j) := by decide

theorem checked_42 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 42 i j) := by
  fin_cases i <;> first | exact cert_42_00 | exact cert_42_01 | exact cert_42_02 | exact cert_42_03 | exact cert_42_04 | exact cert_42_05 | exact cert_42_06 | exact cert_42_07 | exact cert_42_08 | exact cert_42_09 | exact cert_42_10 | exact cert_42_11 | exact cert_42_12 | exact cert_42_13 | exact cert_42_14 | exact cert_42_15

end DagSix
