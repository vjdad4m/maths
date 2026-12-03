import LapForkAction

open Matrix SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def shortPair (i j : Fin 5) : Prop :=
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1)

instance : DecidableRel shortPair := by
  intro i j
  unfold shortPair
  infer_instance

def pairedFork : SimpleGraph (Fin 5) where
  Adj i j := forkGraph.Adj i j ∨ shortPair i j
  symm := ⟨by
    intro i j eq
    rcases eq with h|h
    · exact Or.inl h.symm
    · rcases h with ⟨i1,j2⟩|⟨i2,j1⟩
      · exact Or.inr (Or.inr ⟨j2,i1⟩)
      · exact Or.inr (Or.inl ⟨j1,i2⟩)⟩
  loopless := ⟨by intro i; fin_cases i <;> decide +kernel⟩

instance : DecidableRel pairedFork.Adj := by
  intro i j
  unfold pairedFork
  dsimp only
  infer_instance

end LapComplement
