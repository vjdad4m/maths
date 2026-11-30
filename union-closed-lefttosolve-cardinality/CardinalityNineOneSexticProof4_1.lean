import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic4_1Data : OneSexticBoard := ⟨none, (151, [[488, 41, 426, 428, 440, 457, 458, 460, 472, 481, 482, 484, 496], [424, 43, 449], [456, 42, 425, 420], [480, 44, 393], [56, 448], [392, 45], [416, 46], [57, 394, 417, 464], [58, 396, 418], [60, 408, 452], [432, 450, 11], [13, 386], [14, 385], [25, 388], [26], [28], [35, 400], [37], [38], [49], [50], [52]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic4_1 : oneSexticChecked 4 1 oneSextic4_1Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
