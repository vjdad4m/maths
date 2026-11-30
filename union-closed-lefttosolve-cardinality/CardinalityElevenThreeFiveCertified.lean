import CardinalityElevenThreeFiveCreditCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask

structure TriFiveCertified (p : TriFiveProfile) where
  xs : List ℕ
  rows : List TriRow
  scale : ℕ
  verified : triCreditCheck p.masks xs rows scale

end UnionClosedBoundary.FiniteMask
