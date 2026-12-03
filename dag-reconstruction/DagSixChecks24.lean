import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_24_00 : ∀ j : Fin 32,Valid (chunkMask 24 0 j) := by decide

theorem cert_24_01 : ∀ j : Fin 32,Valid (chunkMask 24 1 j) := by decide

theorem cert_24_02 : ∀ j : Fin 32,Valid (chunkMask 24 2 j) := by decide

theorem cert_24_03 : ∀ j : Fin 32,Valid (chunkMask 24 3 j) := by decide

theorem cert_24_04 : ∀ j : Fin 32,Valid (chunkMask 24 4 j) := by decide

theorem cert_24_05 : ∀ j : Fin 32,Valid (chunkMask 24 5 j) := by decide

theorem cert_24_06 : ∀ j : Fin 32,Valid (chunkMask 24 6 j) := by decide

theorem cert_24_07 : ∀ j : Fin 32,Valid (chunkMask 24 7 j) := by decide

theorem cert_24_08 : ∀ j : Fin 32,Valid (chunkMask 24 8 j) := by decide

theorem cert_24_09 : ∀ j : Fin 32,Valid (chunkMask 24 9 j) := by decide

theorem cert_24_10 : ∀ j : Fin 32,Valid (chunkMask 24 10 j) := by decide

theorem cert_24_11 : ∀ j : Fin 32,Valid (chunkMask 24 11 j) := by decide

theorem cert_24_12 : ∀ j : Fin 32,Valid (chunkMask 24 12 j) := by decide

theorem cert_24_13 : ∀ j : Fin 32,Valid (chunkMask 24 13 j) := by decide

theorem cert_24_14 : ∀ j : Fin 32,Valid (chunkMask 24 14 j) := by decide

theorem cert_24_15 : ∀ j : Fin 32,Valid (chunkMask 24 15 j) := by decide

theorem checked_24 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 24 i j) := by
  fin_cases i <;> first | exact cert_24_00 | exact cert_24_01 | exact cert_24_02 | exact cert_24_03 | exact cert_24_04 | exact cert_24_05 | exact cert_24_06 | exact cert_24_07 | exact cert_24_08 | exact cert_24_09 | exact cert_24_10 | exact cert_24_11 | exact cert_24_12 | exact cert_24_13 | exact cert_24_14 | exact cert_24_15

end DagSix
