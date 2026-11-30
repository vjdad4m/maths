import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask


def packedRows3_7 : List (PackedRow 3) := [
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover3_7 : ∀ P ∈ packedKeysAt 3 7, P ∈ packedRows3_7.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
