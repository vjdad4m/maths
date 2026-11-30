import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic5_2Data : OneSexticBoard := ⟨none, (127, [[385, 398, 406, 410, 412, 422, 426, 428, 434, 436, 440], [386, 397, 405, 409, 421, 425, 433, 453, 457, 465, 481], [388, 395, 403, 419, 451, 458, 466, 482, 329, 26], [392, 391, 454, 468, 484, 323, 21], [400, 460, 488, 325, 330, 38], [416, 472, 326, 337, 11], [448, 7], [387, 396, 432, 338, 353, 25], [389, 394, 464, 332, 354, 19], [390, 393, 480, 340, 35], [401, 418, 452, 496, 344, 22], [402, 417, 456, 356, 13], [404, 424, 449, 368, 14], [408, 420, 450, 360, 49], [321, 28], [322, 37], [324, 41], [328, 50], [336, 42], [352], [44], [52], [56]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic5_2 : oneSexticChecked 5 2 oneSextic5_2Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
