import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic6_3Data : OneSexticBoard := ⟨none, (127, [[385, 398, 406, 410, 412, 422, 426, 428, 434, 436, 440], [386, 397, 405, 409, 421, 425, 433, 453, 457, 465, 481], [388, 395, 403, 419, 451, 458, 466, 482, 201, 337, 26], [392, 391, 454, 468, 484, 195, 325, 338, 38], [400, 460, 488, 197, 202, 323, 356, 41], [416, 472, 198, 209, 329, 340], [448, 7], [387, 396, 432, 210, 225, 326, 344, 21], [389, 394, 464, 204, 226, 353, 19], [390, 393, 480, 212, 330, 35], [401, 418, 452, 496, 216, 360, 22], [402, 417, 456, 228, 354, 11], [404, 424, 449, 240, 332, 25], [408, 420, 450, 232, 368, 13], [193, 14], [194, 28], [196, 42], [200, 37], [208, 44], [224], [321, 50], [322, 49], [324, 56], [328, 52], [336], [352]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic6_3 : oneSexticChecked 6 3 oneSextic6_3Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
