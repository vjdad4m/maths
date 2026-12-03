import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_44_00 : ∀ j : Fin 32,Valid (chunkMask 44 0 j) := by decide

theorem cert_44_01 : ∀ j : Fin 32,Valid (chunkMask 44 1 j) := by decide

theorem cert_44_02 : ∀ j : Fin 32,Valid (chunkMask 44 2 j) := by decide

theorem cert_44_03 : ∀ j : Fin 32,Valid (chunkMask 44 3 j) := by decide

theorem cert_44_04 : ∀ j : Fin 32,Valid (chunkMask 44 4 j) := by decide

theorem cert_44_05 : ∀ j : Fin 32,Valid (chunkMask 44 5 j) := by decide

theorem cert_44_06 : ∀ j : Fin 32,Valid (chunkMask 44 6 j) := by decide

theorem cert_44_07 : ∀ j : Fin 32,Valid (chunkMask 44 7 j) := by decide

theorem cert_44_08 : ∀ j : Fin 32,Valid (chunkMask 44 8 j) := by decide

theorem cert_44_09 : ∀ j : Fin 32,Valid (chunkMask 44 9 j) := by decide

theorem cert_44_10 : ∀ j : Fin 32,Valid (chunkMask 44 10 j) := by decide

theorem cert_44_11 : ∀ j : Fin 32,Valid (chunkMask 44 11 j) := by decide

theorem cert_44_12 : ∀ j : Fin 32,Valid (chunkMask 44 12 j) := by decide

theorem cert_44_13 : ∀ j : Fin 32,Valid (chunkMask 44 13 j) := by decide

theorem cert_44_14 : ∀ j : Fin 32,Valid (chunkMask 44 14 j) := by decide

theorem cert_44_15 : ∀ j : Fin 32,Valid (chunkMask 44 15 j) := by decide

theorem checked_44 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 44 i j) := by
  fin_cases i <;> first | exact cert_44_00 | exact cert_44_01 | exact cert_44_02 | exact cert_44_03 | exact cert_44_04 | exact cert_44_05 | exact cert_44_06 | exact cert_44_07 | exact cert_44_08 | exact cert_44_09 | exact cert_44_10 | exact cert_44_11 | exact cert_44_12 | exact cert_44_13 | exact cert_44_14 | exact cert_44_15

end DagSix
