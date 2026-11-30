import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic4_2Data : OneSexticBoard := ⟨none, (271, [[496, 49, 370, 372, 376, 434, 436, 440, 465, 466, 468, 472, 481, 482, 484, 488], [368, 433, 51, 402, 420, 449], [432, 369, 53, 338, 356], [464, 50, 353, 424], [480, 52, 337, 408], [56, 448], [336, 54, 417], [352, 57, 401], [400, 58, 354], [416, 60, 340], [344, 404, 418, 19], [360, 450, 21], [452, 22], [456, 25], [26, 321], [28, 322], [35, 324], [37, 328], [38, 385], [41, 386], [42, 388], [44], [392]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic4_2 : oneSexticChecked 4 2 oneSextic4_2Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
