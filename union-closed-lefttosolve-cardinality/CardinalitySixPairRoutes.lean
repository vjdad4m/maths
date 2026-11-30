import CardinalitySixPairRouteSide0
import CardinalitySixPairRouteSide1
import CardinalitySixPairRouteSide2
import CardinalitySixPairRouteSide3
import CardinalitySixPairRouteSide4
import CardinalitySixPairRouteSide5
import CardinalitySixPairRouteSide6
import CardinalitySixPairRouteSide7
import CardinalitySixPairRouteSide8
import CardinalitySixPairRouteSide9
import CardinalitySixPairRouteSide10
import CardinalitySixPairRouteSide11
import CardinalitySixPairRouteSide12
import CardinalitySixPairRouteSide13
import CardinalitySixPairRouteSide14
import CardinalitySixPairRouteSide15
import CardinalitySixPairRouteSide16
import CardinalitySixPairRouteSide17
import CardinalitySixPairRouteSide18

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 19500000
set_option synthInstance.maxSize 256

theorem sixPairHasRoute_all (L R : Finset ℕ)
    (l : L∈sixPairWingChoices false) (r : R∈sixPairWingChoices true) :
    sixPairHasRoute (sixPairBase ∪ L ∪ R) := by
  have q : ∀ L∈sixPairWingChoices false, L=∅ ∨ L={11} ∨ L={13} ∨ L={14} ∨ L={11, 13} ∨ L={11, 14} ∨ L={13, 14} ∨ L={9, 11, 13} ∨ L={10, 11, 14} ∨ L={11, 13, 14} ∨ L={12, 13, 14} ∨ L={9, 11, 13, 14} ∨ L={10, 11, 13, 14} ∨ L={11, 12, 13, 14} ∨ L={9, 10, 11, 13, 14} ∨ L={9, 11, 12, 13, 14} ∨ L={10, 11, 12, 13, 14} ∨ L={9, 10, 11, 12, 13, 14} ∨ L={8, 9, 10, 11, 12, 13, 14} := by
    decide +kernel
  rcases q L l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sixPairSideRoute0 R r
  · exact sixPairSideRoute1 R r
  · exact sixPairSideRoute2 R r
  · exact sixPairSideRoute3 R r
  · exact sixPairSideRoute4 R r
  · exact sixPairSideRoute5 R r
  · exact sixPairSideRoute6 R r
  · exact sixPairSideRoute7 R r
  · exact sixPairSideRoute8 R r
  · exact sixPairSideRoute9 R r
  · exact sixPairSideRoute10 R r
  · exact sixPairSideRoute11 R r
  · exact sixPairSideRoute12 R r
  · exact sixPairSideRoute13 R r
  · exact sixPairSideRoute14 R r
  · exact sixPairSideRoute15 R r
  · exact sixPairSideRoute16 R r
  · exact sixPairSideRoute17 R r
  · exact sixPairSideRoute18 R r

#print axioms sixPairHasRoute_all

end UnionClosedBoundary.FiniteMask
