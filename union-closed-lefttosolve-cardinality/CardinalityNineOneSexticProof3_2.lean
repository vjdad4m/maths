import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic3_2Data : OneSexticBoard := ⟨none, (312, [[7, 451, 453, 454, 328, 339, 341, 342, 355, 357, 358, 395, 397, 398, 401, 406, 418, 421, 466, 468, 481, 484], [327, 391, 15, 449, 330, 333, 340, 396, 402, 405, 419, 422, 482], [23, 323, 389, 332, 394, 403, 457, 464], [39, 325, 387, 331, 334, 338, 404, 456, 465], [326, 11, 337, 416, 458, 460], [390, 13, 336, 417], [450, 14, 329, 356], [452, 19, 353, 393], [21, 322, 420], [22, 321], [35, 324], [37, 386], [38, 385], [388, 25, 354], [448, 26], [27, 352], [28, 480], [29, 392], [30, 400], [31], [41], [42], [43], [44], [45], [46], [47], [49], [50], [51], [52], [53], [54], [55]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic3_2 : oneSexticChecked 3 2 oneSextic3_2Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
