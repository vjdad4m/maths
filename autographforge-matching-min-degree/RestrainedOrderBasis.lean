import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat

namespace MaximumMatchingAugment.NonplanarRestrainedOrder
open SimpleGraph Finset
def Restrained {A : Type*} (G : SimpleGraph A) (D : Finset A) : Prop :=
  ∀ v∉D,(∃ x∈D,G.Adj v x) ∧ ∃ y∉D,G.Adj v y

noncomputable def number {A : Type*} (G : SimpleGraph A) : ℕ :=
  sInf {n | ∃ D : Finset A,D.card=n ∧ Restrained G D}

end MaximumMatchingAugment.NonplanarRestrainedOrder
