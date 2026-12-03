import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_60_00 : ∀ j : Fin 32,Valid (chunkMask 60 0 j) := by decide

theorem cert_60_01 : ∀ j : Fin 32,Valid (chunkMask 60 1 j) := by decide

theorem cert_60_02 : ∀ j : Fin 32,Valid (chunkMask 60 2 j) := by decide

theorem cert_60_03 : ∀ j : Fin 32,Valid (chunkMask 60 3 j) := by decide

theorem cert_60_04 : ∀ j : Fin 32,Valid (chunkMask 60 4 j) := by decide

theorem cert_60_05 : ∀ j : Fin 32,Valid (chunkMask 60 5 j) := by decide

theorem cert_60_06 : ∀ j : Fin 32,Valid (chunkMask 60 6 j) := by decide

theorem cert_60_07 : ∀ j : Fin 32,Valid (chunkMask 60 7 j) := by decide

theorem cert_60_08 : ∀ j : Fin 32,Valid (chunkMask 60 8 j) := by decide

theorem cert_60_09 : ∀ j : Fin 32,Valid (chunkMask 60 9 j) := by decide

theorem cert_60_10 : ∀ j : Fin 32,Valid (chunkMask 60 10 j) := by decide

theorem cert_60_11 : ∀ j : Fin 32,Valid (chunkMask 60 11 j) := by decide

theorem cert_60_12 : ∀ j : Fin 32,Valid (chunkMask 60 12 j) := by decide

theorem cert_60_13 : ∀ j : Fin 32,Valid (chunkMask 60 13 j) := by decide

theorem cert_60_14 : ∀ j : Fin 32,Valid (chunkMask 60 14 j) := by decide

theorem cert_60_15 : ∀ j : Fin 32,Valid (chunkMask 60 15 j) := by decide

theorem checked_60 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 60 i j) := by
  fin_cases i <;> first | exact cert_60_00 | exact cert_60_01 | exact cert_60_02 | exact cert_60_03 | exact cert_60_04 | exact cert_60_05 | exact cert_60_06 | exact cert_60_07 | exact cert_60_08 | exact cert_60_09 | exact cert_60_10 | exact cert_60_11 | exact cert_60_12 | exact cert_60_13 | exact cert_60_14 | exact cert_60_15

end DagSix
