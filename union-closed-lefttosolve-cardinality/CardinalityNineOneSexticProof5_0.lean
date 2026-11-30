import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic5_0Data : OneSexticBoard := ⟨none, (31, [[480, 451, 453, 454, 457, 458, 460, 465, 466, 468, 472], [448, 35], [481, 482, 484, 488, 496, 37], [449, 38], [450, 41], [452, 42], [456, 44], [464, 49], [50], [52], [56]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic5_0 : oneSexticChecked 5 0 oneSextic5_0Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
