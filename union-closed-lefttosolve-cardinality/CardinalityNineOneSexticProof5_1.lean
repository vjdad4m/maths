import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic5_1Data : OneSexticBoard := ⟨none, (35, [[412, 460, 468, 472, 397, 398, 405, 406, 409, 410, 428, 436, 440, 29, 449], [396, 464, 453, 454, 457, 458, 484, 488], [404, 456, 465, 466, 496, 25], [408, 452, 30], [28, 448], [388, 60], [392, 21], [400, 13], [389, 394, 432, 22], [390, 393, 480, 26], [401, 420, 450, 14], [402, 424, 52], [44, 385], [56, 386], [416]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic5_1 : oneSexticChecked 5 1 oneSextic5_1Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
