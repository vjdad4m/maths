import CardinalityEightNoSixFourFivesCore

namespace UnionClosedBoundary.EightNoSixFourFives
open Finset EightOneSeven

def branch (a : ℕ) : Bool :=
  let f := addJoins 5 a [7,25] [31]
  let s := addJoins 6 a [7,25] []
  searchSparse 56 10
    (candidates.filter (fun b => decide (a < b) && canAdd [a,7,25] f s b)) [a,7,25] f s

end UnionClosedBoundary.EightNoSixFourFives
