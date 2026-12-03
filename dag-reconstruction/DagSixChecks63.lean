import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_63_00 : ∀ j : Fin 32,Valid (chunkMask 63 0 j) := by decide

theorem cert_63_01 : ∀ j : Fin 32,Valid (chunkMask 63 1 j) := by decide

theorem cert_63_02 : ∀ j : Fin 32,Valid (chunkMask 63 2 j) := by decide

theorem cert_63_03 : ∀ j : Fin 32,Valid (chunkMask 63 3 j) := by decide

theorem cert_63_04 : ∀ j : Fin 32,Valid (chunkMask 63 4 j) := by decide

theorem cert_63_05 : ∀ j : Fin 32,Valid (chunkMask 63 5 j) := by decide

theorem cert_63_06 : ∀ j : Fin 32,Valid (chunkMask 63 6 j) := by decide

theorem cert_63_07 : ∀ j : Fin 32,Valid (chunkMask 63 7 j) := by decide

theorem cert_63_08 : ∀ j : Fin 32,Valid (chunkMask 63 8 j) := by decide

theorem cert_63_09 : ∀ j : Fin 32,Valid (chunkMask 63 9 j) := by decide

theorem cert_63_10 : ∀ j : Fin 32,Valid (chunkMask 63 10 j) := by decide

theorem cert_63_11 : ∀ j : Fin 32,Valid (chunkMask 63 11 j) := by decide

theorem cert_63_12 : ∀ j : Fin 32,Valid (chunkMask 63 12 j) := by decide

theorem cert_63_13 : ∀ j : Fin 32,Valid (chunkMask 63 13 j) := by decide

theorem cert_63_14 : ∀ j : Fin 32,Valid (chunkMask 63 14 j) := by decide

theorem cert_63_15 : ∀ j : Fin 32,Valid (chunkMask 63 15 j) := by decide

theorem checked_63 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 63 i j) := by
  fin_cases i <;> first | exact cert_63_00 | exact cert_63_01 | exact cert_63_02 | exact cert_63_03 | exact cert_63_04 | exact cert_63_05 | exact cert_63_06 | exact cert_63_07 | exact cert_63_08 | exact cert_63_09 | exact cert_63_10 | exact cert_63_11 | exact cert_63_12 | exact cert_63_13 | exact cert_63_14 | exact cert_63_15

end DagSix
