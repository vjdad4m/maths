import CardinalityNinePackedKey
import CardinalityNinePackedBase4_1
import CardinalityNinePackedBase4_2

namespace UnionClosedBoundary.NineMask

private def packedRow4_1_0_0_0_0_1 : PackedRow 4 :=
  ⟨⟨[1, 0, 0, 0],0,1⟩,packedBase4_5,[3, 0, 1, 2, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow4_1_0_0_0_0_2 : PackedRow 4 :=
  ⟨⟨[1, 0, 0, 0],0,2⟩,packedBase4_5,[3, 1, 0, 2, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow4_1_0_0_0_0_4 : PackedRow 4 :=
  ⟨⟨[1, 0, 0, 0],0,4⟩,packedBase4_5,[3, 1, 2, 0, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow4_1_0_0_0_0_8 : PackedRow 4 :=
  ⟨⟨[1, 0, 0, 0],0,8⟩,packedBase4_4,[3, 0, 1, 2, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow4_1_0_0_0_0_16 : PackedRow 4 :=
  ⟨⟨[1, 0, 0, 0],0,16⟩,packedBase4_4,[3, 0, 2, 1, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow4_1_0_0_0_0_32 : PackedRow 4 :=
  ⟨⟨[1, 0, 0, 0],0,32⟩,packedBase4_4,[3, 2, 0, 1, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow4_1_0_0_0_1_0 : PackedRow 4 :=
  ⟨⟨[1, 0, 0, 0],1,0⟩,packedBase4_6,[3, 0, 1, 2, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow4_1_0_0_1_0_0 : PackedRow 4 :=
  ⟨⟨[1, 0, 0, 1],0,0⟩,packedBase4_8,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow4_1_0_1_0_0_0 : PackedRow 4 :=
  ⟨⟨[1, 0, 1, 0],0,0⟩,packedBase4_8,[2, 0, 3, 1, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow4_1_1_0_0_0_0 : PackedRow 4 :=
  ⟨⟨[1, 1, 0, 0],0,0⟩,packedBase4_8,[2, 3, 0, 1, 4, 5, 6, 7, 8],by decide +kernel⟩

def packedRows4_1 : List (PackedRow 4) := [
  packedRow4_1_0_0_0_0_1,
  packedRow4_1_0_0_0_0_2,
  packedRow4_1_0_0_0_0_4,
  packedRow4_1_0_0_0_0_8,
  packedRow4_1_0_0_0_0_16,
  packedRow4_1_0_0_0_0_32,
  packedRow4_1_0_0_0_1_0,
  packedRow4_1_0_0_1_0_0,
  packedRow4_1_0_1_0_0_0,
  packedRow4_1_1_0_0_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover4_1 : ∀ P ∈ packedKeysAt 4 1, P ∈ packedRows4_1.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
