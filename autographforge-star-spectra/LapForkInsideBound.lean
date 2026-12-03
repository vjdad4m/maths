import LapForkInternalCases
import LapForkWitness504
import LapForkWitness513
import LapForkWitness514
import LapForkWitness523
import LapForkWitness524

open SimpleGraph Matrix Polynomial
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem internal_extra_pair_bound (e : Fin 5 ↪ V)
    (edges : ∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s)
    {i j : Fin 5} (adj : G.Adj (e i) (e j))
    (old : ¬forkGraph.Adj i j) (pair : ¬shortPair i j) :
    (17:ℝ)/4≤s := by
  have one (a b : Fin 5) (q : nextForkPair a b) (new : G.Adj (e a) (e b)) :
      (17:ℝ)/4≤s := by
    have m := forkPlus_inside_embedding G e edges new
    rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact forkWitness504_bound G e m s bound
    · exact forkWitness513_bound G e m s bound
    · exact forkWitness514_bound G e m s bound
    · exact forkWitness523_bound G e m s bound
    · exact forkWitness524_bound G e m s bound
  rcases internal_extra_pair_cases i j (fun h=>adj.ne (congrArg e h)) old pair with h|h
  · exact one i j h adj
  · exact one j i h adj.symm

#print axioms internal_extra_pair_bound
end LapComplement
