import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask


def packedRows4_6 : List (PackedRow 4) := [
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover4_6 : ∀ P ∈ packedKeysAt 4 6, P ∈ packedRows4_6.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
