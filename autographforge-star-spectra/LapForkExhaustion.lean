import LapEndpointClassification

open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem fork_embedding_iso_or_pair (e : Fin 5 ↪ V)
    (sur : Function.Surjective e)
    (he : ∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j))
    (other : ∀ i j, G.Adj (e i) (e j) → ¬forkGraph.Adj i j → shortPair i j) :
    Nonempty (forkGraph ≃g G) ∨ Nonempty (pairedFork ≃g G) := by
  let f : Fin 5 ≃ V := Equiv.ofBijective e ⟨e.injective,sur⟩
  by_cases paired : G.Adj (e 1) (e 2)
  · refine Or.inr ⟨⟨f,?_⟩⟩
    intro i j
    change G.Adj (e i) (e j) ↔ forkGraph.Adj i j ∨ shortPair i j
    constructor
    · intro adj
      by_cases existsAlready : forkGraph.Adj i j
      · exact Or.inl existsAlready
      · exact Or.inr (other i j adj existsAlready)
    · rintro (adj|pair)
      · exact he i j adj
      · rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact paired
        · exact paired.symm
  · refine Or.inl ⟨⟨f,?_⟩⟩
    intro i j
    change G.Adj (e i) (e j) ↔ forkGraph.Adj i j
    refine ⟨fun adj=>?_,he i j⟩
    by_contra no
    rcases other i j adj no with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact paired adj
    · exact paired adj.symm

theorem fork_closed_embedding_surj (e : Fin 5 ↪ V) (con : G.Connected)
    (noOut : ¬∃ (i : Fin 5) (w : V), (∀ j,e j≠w) ∧ G.Adj (e i) w) :
    Function.Surjective e := by
  intro v
  have reach := (G.reachable_iff_reflTransGen (e 0) v).mp (con (e 0) v)
  induction reach with
  | refl => exact ⟨0,rfl⟩
  | tail _ adj ih =>
    obtain ⟨i,hi⟩ := ih
    by_contra! h
    exact noOut ⟨i,_,h,hi ▸ adj⟩

#print axioms fork_closed_embedding_surj
end LapComplement
