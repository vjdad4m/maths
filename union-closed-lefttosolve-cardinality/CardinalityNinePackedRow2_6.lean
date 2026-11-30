import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask


def packedRows2_6 : List (PackedRow 2) := [
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover2_6 : ∀ P ∈ packedKeysAt 2 6, P ∈ packedRows2_6.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
