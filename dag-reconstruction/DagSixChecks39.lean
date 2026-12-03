import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_39_00 : ∀ j : Fin 32,Valid (chunkMask 39 0 j) := by decide

theorem cert_39_01 : ∀ j : Fin 32,Valid (chunkMask 39 1 j) := by decide

theorem cert_39_02 : ∀ j : Fin 32,Valid (chunkMask 39 2 j) := by decide

theorem cert_39_03 : ∀ j : Fin 32,Valid (chunkMask 39 3 j) := by decide

theorem cert_39_04 : ∀ j : Fin 32,Valid (chunkMask 39 4 j) := by decide

theorem cert_39_05 : ∀ j : Fin 32,Valid (chunkMask 39 5 j) := by decide

theorem cert_39_06 : ∀ j : Fin 32,Valid (chunkMask 39 6 j) := by decide

theorem cert_39_07 : ∀ j : Fin 32,Valid (chunkMask 39 7 j) := by decide

theorem cert_39_08 : ∀ j : Fin 32,Valid (chunkMask 39 8 j) := by decide

theorem cert_39_09 : ∀ j : Fin 32,Valid (chunkMask 39 9 j) := by decide

theorem cert_39_10 : ∀ j : Fin 32,Valid (chunkMask 39 10 j) := by decide

theorem cert_39_11 : ∀ j : Fin 32,Valid (chunkMask 39 11 j) := by decide

theorem cert_39_12 : ∀ j : Fin 32,Valid (chunkMask 39 12 j) := by decide

theorem cert_39_13 : ∀ j : Fin 32,Valid (chunkMask 39 13 j) := by decide

theorem cert_39_14 : ∀ j : Fin 32,Valid (chunkMask 39 14 j) := by decide

theorem cert_39_15 : ∀ j : Fin 32,Valid (chunkMask 39 15 j) := by decide

theorem checked_39 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 39 i j) := by
  fin_cases i <;> first | exact cert_39_00 | exact cert_39_01 | exact cert_39_02 | exact cert_39_03 | exact cert_39_04 | exact cert_39_05 | exact cert_39_06 | exact cert_39_07 | exact cert_39_08 | exact cert_39_09 | exact cert_39_10 | exact cert_39_11 | exact cert_39_12 | exact cert_39_13 | exact cert_39_14 | exact cert_39_15

end DagSix
