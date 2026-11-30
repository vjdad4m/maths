import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic6_0Data : OneSexticBoard := ⟨none, (3, [[460, 468, 472, 484, 488, 496, 60], [452, 28, 457, 458, 465, 466], [456, 44, 453, 454, 481, 482], [464, 52], [480, 56], [448, 13], [14, 449], [21, 450], [22], [25], [26], [29], [30], [37], [38], [41], [42], [45], [46], [49], [50], [53], [54], [57], [58], [61], [62]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic6_0 : oneSexticChecked 6 0 oneSextic6_0Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
