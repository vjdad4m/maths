import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic6_1Data : OneSexticBoard := ⟨none, (7, [[440, 472, 488, 496, 409, 410, 412, 425, 426, 428, 433, 434, 436, 57, 449], [408, 480, 457, 458, 460, 465, 466, 468], [424, 464, 481, 482, 484, 49], [432, 456, 58], [56, 448], [392, 60], [400, 41], [416, 25], [393, 402, 420, 28], [394, 401, 452, 44], [396, 417, 450, 26], [404, 418], [42, 385], [50, 388], [52, 386]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic6_1 : oneSexticChecked 6 1 oneSextic6_1Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
