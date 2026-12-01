import DagFiveData

namespace DagFive

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block32 : ∀ i : Fin 16, Valid (chunkMask 32 i) := by decide

theorem block33 : ∀ i : Fin 16, Valid (chunkMask 33 i) := by decide

theorem block34 : ∀ i : Fin 16, Valid (chunkMask 34 i) := by decide

theorem block35 : ∀ i : Fin 16, Valid (chunkMask 35 i) := by decide

theorem block36 : ∀ i : Fin 16, Valid (chunkMask 36 i) := by decide

theorem block37 : ∀ i : Fin 16, Valid (chunkMask 37 i) := by decide

theorem block38 : ∀ i : Fin 16, Valid (chunkMask 38 i) := by decide

theorem block39 : ∀ i : Fin 16, Valid (chunkMask 39 i) := by decide

end DagFive
