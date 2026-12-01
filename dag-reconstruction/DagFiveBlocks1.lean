import DagFiveData

namespace DagFive

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block08 : ∀ i : Fin 16, Valid (chunkMask 8 i) := by decide

theorem block09 : ∀ i : Fin 16, Valid (chunkMask 9 i) := by decide

theorem block10 : ∀ i : Fin 16, Valid (chunkMask 10 i) := by decide

theorem block11 : ∀ i : Fin 16, Valid (chunkMask 11 i) := by decide

theorem block12 : ∀ i : Fin 16, Valid (chunkMask 12 i) := by decide

theorem block13 : ∀ i : Fin 16, Valid (chunkMask 13 i) := by decide

theorem block14 : ∀ i : Fin 16, Valid (chunkMask 14 i) := by decide

theorem block15 : ∀ i : Fin 16, Valid (chunkMask 15 i) := by decide

end DagFive
