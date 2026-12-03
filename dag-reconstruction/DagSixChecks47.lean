import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_47_00 : ∀ j : Fin 32,Valid (chunkMask 47 0 j) := by decide

theorem cert_47_01 : ∀ j : Fin 32,Valid (chunkMask 47 1 j) := by decide

theorem cert_47_02 : ∀ j : Fin 32,Valid (chunkMask 47 2 j) := by decide

theorem cert_47_03 : ∀ j : Fin 32,Valid (chunkMask 47 3 j) := by decide

theorem cert_47_04 : ∀ j : Fin 32,Valid (chunkMask 47 4 j) := by decide

theorem cert_47_05 : ∀ j : Fin 32,Valid (chunkMask 47 5 j) := by decide

theorem cert_47_06 : ∀ j : Fin 32,Valid (chunkMask 47 6 j) := by decide

theorem cert_47_07 : ∀ j : Fin 32,Valid (chunkMask 47 7 j) := by decide

theorem cert_47_08 : ∀ j : Fin 32,Valid (chunkMask 47 8 j) := by decide

theorem cert_47_09 : ∀ j : Fin 32,Valid (chunkMask 47 9 j) := by decide

theorem cert_47_10 : ∀ j : Fin 32,Valid (chunkMask 47 10 j) := by decide

theorem cert_47_11 : ∀ j : Fin 32,Valid (chunkMask 47 11 j) := by decide

theorem cert_47_12 : ∀ j : Fin 32,Valid (chunkMask 47 12 j) := by decide

theorem cert_47_13 : ∀ j : Fin 32,Valid (chunkMask 47 13 j) := by decide

theorem cert_47_14 : ∀ j : Fin 32,Valid (chunkMask 47 14 j) := by decide

theorem cert_47_15 : ∀ j : Fin 32,Valid (chunkMask 47 15 j) := by decide

theorem checked_47 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 47 i j) := by
  fin_cases i <;> first | exact cert_47_00 | exact cert_47_01 | exact cert_47_02 | exact cert_47_03 | exact cert_47_04 | exact cert_47_05 | exact cert_47_06 | exact cert_47_07 | exact cert_47_08 | exact cert_47_09 | exact cert_47_10 | exact cert_47_11 | exact cert_47_12 | exact cert_47_13 | exact cert_47_14 | exact cert_47_15

end DagSix
