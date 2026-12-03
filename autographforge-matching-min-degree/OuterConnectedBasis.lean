import MatchingTotal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace MaximumMatchingAugment.NonplanarOrderRowsFurther
open SimpleGraph MatchingTotal Finset

def OuterConnected {A : Type*} (G : SimpleGraph A) (D : Finset A) : Prop :=
  Dominates G D ∧ (G.induce {v | v∉D}).Connected
noncomputable def outerNumber {A : Type*} (G : SimpleGraph A) : ℕ :=
  sInf {n | ∃ D : Finset A,D.card=n ∧ OuterConnected G D}

end MaximumMatchingAugment.NonplanarOrderRowsFurther
