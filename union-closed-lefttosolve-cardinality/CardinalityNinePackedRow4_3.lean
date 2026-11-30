import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask


def packedRows4_3 : List (PackedRow 4) := [
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover4_3 : ∀ P ∈ packedKeysAt 4 3, P ∈ packedRows4_3.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
