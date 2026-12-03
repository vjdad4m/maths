import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_08_00 : ∀ j : Fin 32,Valid (chunkMask 8 0 j) := by decide

theorem cert_08_01 : ∀ j : Fin 32,Valid (chunkMask 8 1 j) := by decide

theorem cert_08_02 : ∀ j : Fin 32,Valid (chunkMask 8 2 j) := by decide

theorem cert_08_03 : ∀ j : Fin 32,Valid (chunkMask 8 3 j) := by decide

theorem cert_08_04 : ∀ j : Fin 32,Valid (chunkMask 8 4 j) := by decide

theorem cert_08_05 : ∀ j : Fin 32,Valid (chunkMask 8 5 j) := by decide

theorem cert_08_06 : ∀ j : Fin 32,Valid (chunkMask 8 6 j) := by decide

theorem cert_08_07 : ∀ j : Fin 32,Valid (chunkMask 8 7 j) := by decide

theorem cert_08_08 : ∀ j : Fin 32,Valid (chunkMask 8 8 j) := by decide

theorem cert_08_09 : ∀ j : Fin 32,Valid (chunkMask 8 9 j) := by decide

theorem cert_08_10 : ∀ j : Fin 32,Valid (chunkMask 8 10 j) := by decide

theorem cert_08_11 : ∀ j : Fin 32,Valid (chunkMask 8 11 j) := by decide

theorem cert_08_12 : ∀ j : Fin 32,Valid (chunkMask 8 12 j) := by decide

theorem cert_08_13 : ∀ j : Fin 32,Valid (chunkMask 8 13 j) := by decide

theorem cert_08_14 : ∀ j : Fin 32,Valid (chunkMask 8 14 j) := by decide

theorem cert_08_15 : ∀ j : Fin 32,Valid (chunkMask 8 15 j) := by decide

theorem checked_08 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 8 i j) := by
  fin_cases i <;> first | exact cert_08_00 | exact cert_08_01 | exact cert_08_02 | exact cert_08_03 | exact cert_08_04 | exact cert_08_05 | exact cert_08_06 | exact cert_08_07 | exact cert_08_08 | exact cert_08_09 | exact cert_08_10 | exact cert_08_11 | exact cert_08_12 | exact cert_08_13 | exact cert_08_14 | exact cert_08_15

end DagSix
