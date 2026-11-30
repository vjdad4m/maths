import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask


def packedRows4_5 : List (PackedRow 4) := [
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover4_5 : ∀ P ∈ packedKeysAt 4 5, P ∈ packedRows4_5.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
