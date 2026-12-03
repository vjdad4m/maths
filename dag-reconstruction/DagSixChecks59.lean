import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_59_00 : ∀ j : Fin 32,Valid (chunkMask 59 0 j) := by decide

theorem cert_59_01 : ∀ j : Fin 32,Valid (chunkMask 59 1 j) := by decide

theorem cert_59_02 : ∀ j : Fin 32,Valid (chunkMask 59 2 j) := by decide

theorem cert_59_03 : ∀ j : Fin 32,Valid (chunkMask 59 3 j) := by decide

theorem cert_59_04 : ∀ j : Fin 32,Valid (chunkMask 59 4 j) := by decide

theorem cert_59_05 : ∀ j : Fin 32,Valid (chunkMask 59 5 j) := by decide

theorem cert_59_06 : ∀ j : Fin 32,Valid (chunkMask 59 6 j) := by decide

theorem cert_59_07 : ∀ j : Fin 32,Valid (chunkMask 59 7 j) := by decide

theorem cert_59_08 : ∀ j : Fin 32,Valid (chunkMask 59 8 j) := by decide

theorem cert_59_09 : ∀ j : Fin 32,Valid (chunkMask 59 9 j) := by decide

theorem cert_59_10 : ∀ j : Fin 32,Valid (chunkMask 59 10 j) := by decide

theorem cert_59_11 : ∀ j : Fin 32,Valid (chunkMask 59 11 j) := by decide

theorem cert_59_12 : ∀ j : Fin 32,Valid (chunkMask 59 12 j) := by decide

theorem cert_59_13 : ∀ j : Fin 32,Valid (chunkMask 59 13 j) := by decide

theorem cert_59_14 : ∀ j : Fin 32,Valid (chunkMask 59 14 j) := by decide

theorem cert_59_15 : ∀ j : Fin 32,Valid (chunkMask 59 15 j) := by decide

theorem checked_59 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 59 i j) := by
  fin_cases i <;> first | exact cert_59_00 | exact cert_59_01 | exact cert_59_02 | exact cert_59_03 | exact cert_59_04 | exact cert_59_05 | exact cert_59_06 | exact cert_59_07 | exact cert_59_08 | exact cert_59_09 | exact cert_59_10 | exact cert_59_11 | exact cert_59_12 | exact cert_59_13 | exact cert_59_14 | exact cert_59_15

end DagSix
