import CardinalityNineIntervals
import CardinalityNineDirectCredit
import CardinalityPairedCliqueSearch

namespace UnionClosedBoundary.NineMask

def noSixTripleOk (a b : ℕ) : Bool := width (a &&& b) != 0
def noSixQuarticOk (a b : ℕ) : Bool := width (a &&& b) != 2

def anchoredRankBoard (r anchor : ℕ) (ok : ℕ → ℕ → Bool) : List ℕ :=
  (List.range 512).filter (fun a => width a == r && a != anchor && ok anchor a)

def noSixTriples : List ℕ := anchoredRankBoard 3 7 noSixTripleOk
def noSixQuartics : List ℕ := anchoredRankBoard 4 15 noSixQuarticOk

theorem noSixBoardLengths : noSixTriples.length ≤ 64 ∧ noSixQuartics.length ≤ 66 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 19000 in
theorem noSixTriplesCert : searchPairedClique noSixTripleOk 64 28 noSixTriples = false :=
    by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem noSixQuarticsCert : searchPairedClique noSixQuarticOk 66 11 noSixQuartics = false :=
    by decide +kernel

#print axioms noSixTriplesCert
#print axioms noSixQuarticsCert
end UnionClosedBoundary.NineMask
