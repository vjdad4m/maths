import CardinalityNinePackedKey
import CardinalityNinePackedBase2_1
import CardinalityNinePackedBase2_10
import CardinalityNinePackedBase2_2
import CardinalityNinePackedBase2_6
import CardinalityNinePackedBase2_7
import CardinalityNinePackedBase2_8
import CardinalityNinePackedBase2_9

namespace UnionClosedBoundary.NineMask

private def packedRow2_1_0_0_1 : PackedRow 2 :=
  ⟨⟨[1, 0],0,1⟩,packedBase2_5,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_0_1_0 : PackedRow 2 :=
  ⟨⟨[1, 0],1,0⟩,packedBase2_6,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_0_1_1 : PackedRow 2 :=
  ⟨⟨[1, 0],1,1⟩,packedBase2_7,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_0_2_0 : PackedRow 2 :=
  ⟨⟨[1, 0],2,0⟩,packedBase2_8,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_0_2_1 : PackedRow 2 :=
  ⟨⟨[1, 0],2,1⟩,packedBase2_9,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_0_3_0 : PackedRow 2 :=
  ⟨⟨[1, 0],3,0⟩,packedBase2_10,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_0_3_1 : PackedRow 2 :=
  ⟨⟨[1, 0],3,1⟩,packedBase2_11,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_1_0_0 : PackedRow 2 :=
  ⟨⟨[1, 1],0,0⟩,packedBase2_27,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_1_0_1 : PackedRow 2 :=
  ⟨⟨[1, 1],0,1⟩,packedBase2_28,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_1_1_0 : PackedRow 2 :=
  ⟨⟨[1, 1],1,0⟩,packedBase2_29,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_1_1_1 : PackedRow 2 :=
  ⟨⟨[1, 1],1,1⟩,packedBase2_30,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_1_2_0 : PackedRow 2 :=
  ⟨⟨[1, 1],2,0⟩,packedBase2_31,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_1_2_1 : PackedRow 2 :=
  ⟨⟨[1, 1],2,1⟩,packedBase2_32,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_2_0_0 : PackedRow 2 :=
  ⟨⟨[1, 2],0,0⟩,packedBase2_33,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_2_0_1 : PackedRow 2 :=
  ⟨⟨[1, 2],0,1⟩,packedBase2_34,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_2_1_0 : PackedRow 2 :=
  ⟨⟨[1, 2],1,0⟩,packedBase2_35,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_2_1_1 : PackedRow 2 :=
  ⟨⟨[1, 2],1,1⟩,packedBase2_36,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_2_2_0 : PackedRow 2 :=
  ⟨⟨[1, 2],2,0⟩,packedBase2_37,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_3_0_0 : PackedRow 2 :=
  ⟨⟨[1, 3],0,0⟩,packedBase2_38,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_3_0_1 : PackedRow 2 :=
  ⟨⟨[1, 3],0,1⟩,packedBase2_39,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_3_1_0 : PackedRow 2 :=
  ⟨⟨[1, 3],1,0⟩,packedBase2_40,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_1_4_0_0 : PackedRow 2 :=
  ⟨⟨[1, 4],0,0⟩,packedBase2_41,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩

def packedRows2_1 : List (PackedRow 2) := [
  packedRow2_1_0_0_1,
  packedRow2_1_0_1_0,
  packedRow2_1_0_1_1,
  packedRow2_1_0_2_0,
  packedRow2_1_0_2_1,
  packedRow2_1_0_3_0,
  packedRow2_1_0_3_1,
  packedRow2_1_1_0_0,
  packedRow2_1_1_0_1,
  packedRow2_1_1_1_0,
  packedRow2_1_1_1_1,
  packedRow2_1_1_2_0,
  packedRow2_1_1_2_1,
  packedRow2_1_2_0_0,
  packedRow2_1_2_0_1,
  packedRow2_1_2_1_0,
  packedRow2_1_2_1_1,
  packedRow2_1_2_2_0,
  packedRow2_1_3_0_0,
  packedRow2_1_3_0_1,
  packedRow2_1_3_1_0,
  packedRow2_1_4_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover2_1 : ∀ P ∈ packedKeysAt 2 1, P ∈ packedRows2_1.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
