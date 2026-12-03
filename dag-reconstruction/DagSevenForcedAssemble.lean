import DagSevenForcedIndex
import DagSevenForcedSound
import DagSevenFullTagSound

namespace DagSeven

/-- Assemble the 8,192 checked blocks using Euclidean division of a mask. -/
theorem forcedWitnessAll
    (cover : ∀ b : Fin 8192, ∀ i : Fin 256, ForcedWitness (forcedIndex b i))
    (m : Mask) : ForcedWitness m := by
  let b : Fin 8192 := ⟨m.val/256,by
    have hm := m.isLt
    change m.val < 2097152 at hm
    omega⟩
  let i : Fin 256 := ⟨m.val%256, Nat.mod_lt _ (by decide)⟩
  have eq : forcedIndex b i=m := by
    apply Fin.ext
    change 256*(m.val/256)+m.val%256=m.val
    omega
  rw [←eq]; exact cover b i

theorem reconstruct_seven_from_blocks
    (cover : ∀ b : Fin 8192, ∀ i : Fin 256, ForcedWitness (forcedIndex b i))
    {G H : DagPathSquare.Graph 7}
    (d : DagPathSquare.SameDeck G H) (g : WellFounded (fun i j=>G i j=true)) :
    DagPathSquare.Iso G H :=
  reconstruct_seven_from_replay full_tag_sound (fun m _ => forcedWitnessAll cover m) d g

#print axioms reconstruct_seven_from_blocks
end DagSeven
