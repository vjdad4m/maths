import DagSevenPilotSetup
open DagPathSquare
namespace DagSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pilot_iso_2 : ∀ m : Fin 32,
    Valid pilotFastTag pilotBucket pilotWitness pilotBucketFuel (pilotMask 2 m) := by
  decide +kernel

theorem pilot_tags_2_0 : ∀ k : Fin 8,
    PilotTagSound (pilotMask 2 ⟨0+k.val, by have := k.isLt; omega⟩) := by
  decide +kernel

theorem pilot_tags_2_1 : ∀ k : Fin 8,
    PilotTagSound (pilotMask 2 ⟨8+k.val, by have := k.isLt; omega⟩) := by
  decide +kernel

theorem pilot_tags_2_2 : ∀ k : Fin 8,
    PilotTagSound (pilotMask 2 ⟨16+k.val, by have := k.isLt; omega⟩) := by
  decide +kernel

theorem pilot_tags_2_3 : ∀ k : Fin 8,
    PilotTagSound (pilotMask 2 ⟨24+k.val, by have := k.isLt; omega⟩) := by
  decide +kernel

theorem pilot_tags_2 (m : Fin 32) : PilotTagSound (pilotMask 2 m) := by
  let k : Fin 8 := ⟨m.val%8, Nat.mod_lt _ (by decide)⟩
  have q (n : ℕ) (h : m.val/8=n) : m.val=8*n+k.val := by
    change m.val=8*n+m.val%8
    omega
  have s : m.val/8<4 := by have := m.isLt; omega
  have z : m.val/8=0 ∨ m.val/8=1 ∨ m.val/8=2 ∨ m.val/8=3 := by omega
  rcases z with z|z|z|z
  · have eq : m=(⟨0+k.val,by have := k.isLt; omega⟩ : Fin 32) := Fin.ext (by have := q 0 z; omega)
    rw [eq]
    exact pilot_tags_2_0 k
  · have eq : m=(⟨8+k.val,by have := k.isLt; omega⟩ : Fin 32) := Fin.ext (by have := q 1 z; omega)
    rw [eq]
    exact pilot_tags_2_1 k
  · have eq : m=(⟨16+k.val,by have := k.isLt; omega⟩ : Fin 32) := Fin.ext (by have := q 2 z; omega)
    rw [eq]
    exact pilot_tags_2_2 k
  · have eq : m=(⟨24+k.val,by have := k.isLt; omega⟩ : Fin 32) := Fin.ext (by have := q 3 z; omega)
    rw [eq]
    exact pilot_tags_2_3 k

end DagSeven
