import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_57_00 : ∀ j : Fin 32,Valid (chunkMask 57 0 j) := by decide

theorem cert_57_01 : ∀ j : Fin 32,Valid (chunkMask 57 1 j) := by decide

theorem cert_57_02 : ∀ j : Fin 32,Valid (chunkMask 57 2 j) := by decide

theorem cert_57_03 : ∀ j : Fin 32,Valid (chunkMask 57 3 j) := by decide

theorem cert_57_04 : ∀ j : Fin 32,Valid (chunkMask 57 4 j) := by decide

theorem cert_57_05 : ∀ j : Fin 32,Valid (chunkMask 57 5 j) := by decide

theorem cert_57_06 : ∀ j : Fin 32,Valid (chunkMask 57 6 j) := by decide

theorem cert_57_07 : ∀ j : Fin 32,Valid (chunkMask 57 7 j) := by decide

theorem cert_57_08 : ∀ j : Fin 32,Valid (chunkMask 57 8 j) := by decide

theorem cert_57_09 : ∀ j : Fin 32,Valid (chunkMask 57 9 j) := by decide

theorem cert_57_10 : ∀ j : Fin 32,Valid (chunkMask 57 10 j) := by decide

theorem cert_57_11 : ∀ j : Fin 32,Valid (chunkMask 57 11 j) := by decide

theorem cert_57_12 : ∀ j : Fin 32,Valid (chunkMask 57 12 j) := by decide

theorem cert_57_13 : ∀ j : Fin 32,Valid (chunkMask 57 13 j) := by decide

theorem cert_57_14 : ∀ j : Fin 32,Valid (chunkMask 57 14 j) := by decide

theorem cert_57_15 : ∀ j : Fin 32,Valid (chunkMask 57 15 j) := by decide

theorem checked_57 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 57 i j) := by
  fin_cases i <;> first | exact cert_57_00 | exact cert_57_01 | exact cert_57_02 | exact cert_57_03 | exact cert_57_04 | exact cert_57_05 | exact cert_57_06 | exact cert_57_07 | exact cert_57_08 | exact cert_57_09 | exact cert_57_10 | exact cert_57_11 | exact cert_57_12 | exact cert_57_13 | exact cert_57_14 | exact cert_57_15

end DagSix
