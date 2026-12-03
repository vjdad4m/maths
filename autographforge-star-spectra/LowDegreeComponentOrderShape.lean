import CyclicOrdinal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
open SimpleGraph
namespace LapComplement
variable {V : Type*} (G : SimpleGraph V)
structure ComponentCyclicOrder (C : G.ConnectedComponent) where
  size : ℕ
  order : Fin size ≃ C.supp
  edges : ∀ i j,C.toSimpleGraph.Adj (order i) (order j) → cyclicAdj i j

end LapComplement
