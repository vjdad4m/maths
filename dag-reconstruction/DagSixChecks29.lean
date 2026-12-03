import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_29_00 : ∀ j : Fin 32,Valid (chunkMask 29 0 j) := by decide

theorem cert_29_01 : ∀ j : Fin 32,Valid (chunkMask 29 1 j) := by decide

theorem cert_29_02 : ∀ j : Fin 32,Valid (chunkMask 29 2 j) := by decide

theorem cert_29_03 : ∀ j : Fin 32,Valid (chunkMask 29 3 j) := by decide

theorem cert_29_04 : ∀ j : Fin 32,Valid (chunkMask 29 4 j) := by decide

theorem cert_29_05 : ∀ j : Fin 32,Valid (chunkMask 29 5 j) := by decide

theorem cert_29_06 : ∀ j : Fin 32,Valid (chunkMask 29 6 j) := by decide

theorem cert_29_07 : ∀ j : Fin 32,Valid (chunkMask 29 7 j) := by decide

theorem cert_29_08 : ∀ j : Fin 32,Valid (chunkMask 29 8 j) := by decide

theorem cert_29_09 : ∀ j : Fin 32,Valid (chunkMask 29 9 j) := by decide

theorem cert_29_10 : ∀ j : Fin 32,Valid (chunkMask 29 10 j) := by decide

theorem cert_29_11 : ∀ j : Fin 32,Valid (chunkMask 29 11 j) := by decide

theorem cert_29_12 : ∀ j : Fin 32,Valid (chunkMask 29 12 j) := by decide

theorem cert_29_13 : ∀ j : Fin 32,Valid (chunkMask 29 13 j) := by decide

theorem cert_29_14 : ∀ j : Fin 32,Valid (chunkMask 29 14 j) := by decide

theorem cert_29_15 : ∀ j : Fin 32,Valid (chunkMask 29 15 j) := by decide

theorem checked_29 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 29 i j) := by
  fin_cases i <;> first | exact cert_29_00 | exact cert_29_01 | exact cert_29_02 | exact cert_29_03 | exact cert_29_04 | exact cert_29_05 | exact cert_29_06 | exact cert_29_07 | exact cert_29_08 | exact cert_29_09 | exact cert_29_10 | exact cert_29_11 | exact cert_29_12 | exact cert_29_13 | exact cert_29_14 | exact cert_29_15

end DagSix
