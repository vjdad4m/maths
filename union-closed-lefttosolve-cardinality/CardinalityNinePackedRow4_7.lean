import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask


def packedRows4_7 : List (PackedRow 4) := [
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover4_7 : ∀ P ∈ packedKeysAt 4 7, P ∈ packedRows4_7.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
