import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask


def packedRows3_5 : List (PackedRow 3) := [
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover3_5 : ∀ P ∈ packedKeysAt 3 5, P ∈ packedRows3_5.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
