import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic3_0Data : OneSexticBoard := ⟨none, (59, [[452, 451, 457, 458, 465, 466, 472, 481, 482, 488, 496, 7], [448, 13], [453, 454, 460, 468, 484, 14], [449, 21], [450, 22], [456, 28], [464, 37], [480, 38], [44], [52]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic3_0 : oneSexticChecked 3 0 oneSextic3_0Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
