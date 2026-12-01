import DagFiveData

namespace DagFive

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block24 : ∀ i : Fin 16, Valid (chunkMask 24 i) := by decide

theorem block25 : ∀ i : Fin 16, Valid (chunkMask 25 i) := by decide

theorem block26 : ∀ i : Fin 16, Valid (chunkMask 26 i) := by decide

theorem block27 : ∀ i : Fin 16, Valid (chunkMask 27 i) := by decide

theorem block28 : ∀ i : Fin 16, Valid (chunkMask 28 i) := by decide

theorem block29 : ∀ i : Fin 16, Valid (chunkMask 29 i) := by decide

theorem block30 : ∀ i : Fin 16, Valid (chunkMask 30 i) := by decide

theorem block31 : ∀ i : Fin 16, Valid (chunkMask 31 i) := by decide

end DagFive
