import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask


def packedRows3_6 : List (PackedRow 3) := [
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover3_6 : ∀ P ∈ packedKeysAt 3 6, P ∈ packedRows3_6.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
