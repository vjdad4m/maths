import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask


def packedRows2_7 : List (PackedRow 2) := [
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover2_7 : ∀ P ∈ packedKeysAt 2 7, P ∈ packedRows2_7.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
