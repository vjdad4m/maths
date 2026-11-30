import CardinalitySixPairExtendRouteSide0
import CardinalitySixPairExtendRouteSide1
import CardinalitySixPairExtendRouteSide2
import CardinalitySixPairExtendRouteSide3
import CardinalitySixPairExtendRouteSide4
import CardinalitySixPairExtendRouteSide5
import CardinalitySixPairExtendRouteSide6
import CardinalitySixPairExtendRouteSide7
import CardinalitySixPairExtendRouteSide8
import CardinalitySixPairExtendRouteSide9
import CardinalitySixPairExtendRouteSide10
import CardinalitySixPairExtendRouteSide11
import CardinalitySixPairExtendRouteSide12
import CardinalitySixPairExtendRouteSide13
import CardinalitySixPairExtendRouteSide14
import CardinalitySixPairExtendRouteSide15
import CardinalitySixPairExtendRouteSide16
import CardinalitySixPairExtendRouteSide17
import CardinalitySixPairExtendRouteSide18

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 19500000
set_option synthInstance.maxSize 256

theorem sixPairExtendHasRoute_all (L R : Finset ℕ)
    (l : L∈sixPairWingChoices false) (r : R∈sixPairWingChoices true) :
    sixPairExtendHasRoute (sixPairBase ∪ L ∪ R) := by
  have q : ∀ L∈sixPairWingChoices false, L=∅ ∨ L={11} ∨ L={13} ∨ L={14} ∨ L={11, 13} ∨ L={11, 14} ∨ L={13, 14} ∨ L={9, 11, 13} ∨ L={10, 11, 14} ∨ L={11, 13, 14} ∨ L={12, 13, 14} ∨ L={9, 11, 13, 14} ∨ L={10, 11, 13, 14} ∨ L={11, 12, 13, 14} ∨ L={9, 10, 11, 13, 14} ∨ L={9, 11, 12, 13, 14} ∨ L={10, 11, 12, 13, 14} ∨ L={9, 10, 11, 12, 13, 14} ∨ L={8, 9, 10, 11, 12, 13, 14} := by
    decide +kernel
  rcases q L l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sixPairExtendSideRoute0 R r
  · exact sixPairExtendSideRoute1 R r
  · exact sixPairExtendSideRoute2 R r
  · exact sixPairExtendSideRoute3 R r
  · exact sixPairExtendSideRoute4 R r
  · exact sixPairExtendSideRoute5 R r
  · exact sixPairExtendSideRoute6 R r
  · exact sixPairExtendSideRoute7 R r
  · exact sixPairExtendSideRoute8 R r
  · exact sixPairExtendSideRoute9 R r
  · exact sixPairExtendSideRoute10 R r
  · exact sixPairExtendSideRoute11 R r
  · exact sixPairExtendSideRoute12 R r
  · exact sixPairExtendSideRoute13 R r
  · exact sixPairExtendSideRoute14 R r
  · exact sixPairExtendSideRoute15 R r
  · exact sixPairExtendSideRoute16 R r
  · exact sixPairExtendSideRoute17 R r
  · exact sixPairExtendSideRoute18 R r

#print axioms sixPairExtendHasRoute_all

end UnionClosedBoundary.FiniteMask
