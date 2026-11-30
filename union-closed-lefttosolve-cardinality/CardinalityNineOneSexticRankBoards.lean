import CardinalityNineNoSexticClique

namespace UnionClosedBoundary.NineMask

def oneSexticUnionOk (a b : ℕ) : Bool := width (a ||| b) != 6 || ((a ||| b) == 63)

def oneSexticRankBoard (r l m : ℕ) : List ℕ :=
  (List.range 512).filter fun a =>
    width a == r && a != l && a != m && oneSexticUnionOk l a && oneSexticUnionOk m a

def oneSexticTriples : List ℕ := oneSexticRankBoard 3 7 56
def oneSexticQuartics : List ℕ := oneSexticRankBoard 4 15 51

theorem oneSexticRankLengths : oneSexticTriples.length ≤ 45 ∧ oneSexticQuartics.length ≤ 43 :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 22000 in
theorem oneSexticTriplesCert : searchPairedClique oneSexticUnionOk 45 19 oneSexticTriples = false :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 22000 in
theorem oneSexticQuarticsCert : searchPairedClique oneSexticUnionOk 43 20 oneSexticQuartics = false :=
  by decide +kernel

#print axioms oneSexticTriplesCert
#print axioms oneSexticQuarticsCert
end UnionClosedBoundary.NineMask
