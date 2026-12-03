import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_53_00 : ∀ j : Fin 32,Valid (chunkMask 53 0 j) := by decide

theorem cert_53_01 : ∀ j : Fin 32,Valid (chunkMask 53 1 j) := by decide

theorem cert_53_02 : ∀ j : Fin 32,Valid (chunkMask 53 2 j) := by decide

theorem cert_53_03 : ∀ j : Fin 32,Valid (chunkMask 53 3 j) := by decide

theorem cert_53_04 : ∀ j : Fin 32,Valid (chunkMask 53 4 j) := by decide

theorem cert_53_05 : ∀ j : Fin 32,Valid (chunkMask 53 5 j) := by decide

theorem cert_53_06 : ∀ j : Fin 32,Valid (chunkMask 53 6 j) := by decide

theorem cert_53_07 : ∀ j : Fin 32,Valid (chunkMask 53 7 j) := by decide

theorem cert_53_08 : ∀ j : Fin 32,Valid (chunkMask 53 8 j) := by decide

theorem cert_53_09 : ∀ j : Fin 32,Valid (chunkMask 53 9 j) := by decide

theorem cert_53_10 : ∀ j : Fin 32,Valid (chunkMask 53 10 j) := by decide

theorem cert_53_11 : ∀ j : Fin 32,Valid (chunkMask 53 11 j) := by decide

theorem cert_53_12 : ∀ j : Fin 32,Valid (chunkMask 53 12 j) := by decide

theorem cert_53_13 : ∀ j : Fin 32,Valid (chunkMask 53 13 j) := by decide

theorem cert_53_14 : ∀ j : Fin 32,Valid (chunkMask 53 14 j) := by decide

theorem cert_53_15 : ∀ j : Fin 32,Valid (chunkMask 53 15 j) := by decide

theorem checked_53 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 53 i j) := by
  fin_cases i <;> first | exact cert_53_00 | exact cert_53_01 | exact cert_53_02 | exact cert_53_03 | exact cert_53_04 | exact cert_53_05 | exact cert_53_06 | exact cert_53_07 | exact cert_53_08 | exact cert_53_09 | exact cert_53_10 | exact cert_53_11 | exact cert_53_12 | exact cert_53_13 | exact cert_53_14 | exact cert_53_15

end DagSix
