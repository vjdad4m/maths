import CardinalityEightTwoSevenRanksCore
import CardinalityCliquePairCap

namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven

def outsideNeighbors (s a : ℕ) : List ℕ :=
  (board {s} 4).filter (fun b => b != a && good {s} a b)

def outsideCheck (s a : ℕ) : Prop :=
  searchClique (good {s}) 256 10 (outsideNeighbors s a) = false

def profileCheck (S : Finset ℕ) : Prop :=
  searchClique (good S) 256 16 (board S 4) = false

def tripleProfileCheck (S : Finset ℕ) : Prop :=
  pairCapacity (good S) 256 (board S 4) ≤ 24

end UnionClosedBoundary.EightTwoSeven
