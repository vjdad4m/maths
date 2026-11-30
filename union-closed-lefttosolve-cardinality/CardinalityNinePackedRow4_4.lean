import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask


def packedRows4_4 : List (PackedRow 4) := [
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover4_4 : ∀ P ∈ packedKeysAt 4 4, P ∈ packedRows4_4.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
