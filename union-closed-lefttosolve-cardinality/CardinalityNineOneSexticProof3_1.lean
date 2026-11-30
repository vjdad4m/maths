import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
def oneSextic3_1Data : OneSexticBoard := ⟨none, (185, [[454, 7, 398, 406, 422, 451, 453, 458, 460, 466, 468, 482, 484], [390, 15, 449], [450, 14, 391, 404], [452, 22, 387], [38, 448], [386, 23], [388, 30], [39, 389, 394, 464], [46, 396, 402, 480], [54, 418], [420, 456, 11], [13, 400], [19, 392], [21, 416], [26, 385], [28], [35], [37], [42], [44], [50], [52]]), fun _ => (0,[])⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic3_1 : oneSexticChecked 3 1 oneSextic3_1Data :=
  ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

end UnionClosedBoundary.NineMask
