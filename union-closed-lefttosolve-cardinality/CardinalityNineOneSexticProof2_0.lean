import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary.NineMask
private def oneSextic2_0Anchor : ℕ → OneSexticWitness
  | 31 => (12, [[481, 482, 496, 51, 484, 488], [480, 19], [35], [49], [50], [7], [11], [21], [22], [23], [25], [26], [27], [37], [38], [39], [41], [42], [43], [52], [53], [54], [55], [56], [57], [58], [59]])
  | 47 => (12, [[465, 466, 496, 51, 468, 472], [464, 19], [35], [49], [50], [7], [11], [21], [22], [23], [25], [26], [27], [37], [38], [39], [41], [42], [43], [52], [53], [54], [55], [56], [57], [58], [59]])
  | 55 => (13, [[50, 458, 472, 488], [51, 456], [54], [58], [19], [22], [26], [35], [38], [42], [49], [52], [56]])
  | 59 => (13, [[50, 454, 468, 484], [51, 452], [54], [58], [19], [22], [26], [35], [38], [42], [49], [52], [56]])
  | 61 => (61, [[450, 453, 457, 460, 465, 468, 472, 481, 484, 488, 496, 7], [448, 11], [451, 454, 458, 466, 482, 14], [449, 19], [452, 22], [456, 26], [464, 35], [480, 38], [42], [50]])
  | 62 => (62, [[449, 454, 458, 460, 466, 468, 472, 482, 484, 488, 496, 7], [448, 11], [451, 453, 457, 465, 481, 13], [450, 19], [452, 21], [456, 25], [464, 35], [480, 37], [41], [49]])
  | 451 => (1, [[62], [60, 448], [450]])
  | 453 => (3, [[60, 452], [56, 448], [57, 449], [58], [61], [62]])
  | 454 => (3, [[60, 452], [56, 448], [57, 450], [58], [61], [62]])
  | 457 => (3, [[60, 456], [52, 448], [53, 449], [54], [61], [62]])
  | 458 => (3, [[60, 456], [52, 448], [53, 450], [54], [61], [62]])
  | 460 => (4, [[59, 456], [51, 448], [57], [58], [49], [50]])
  | 465 => (3, [[60, 464], [44, 448], [45, 449], [46], [61], [62]])
  | 466 => (3, [[60, 464], [44, 448], [45, 450], [46], [61], [62]])
  | 468 => (4, [[59, 464], [43, 448], [57], [58], [41], [42]])
  | 472 => (4, [[456], [464], [448]])
  | 481 => (3, [[60, 480], [28, 448], [29, 449], [30], [61], [62]])
  | 482 => (3, [[60, 480], [28, 448], [29, 450], [30], [61], [62]])
  | 484 => (4, [[59, 480], [27, 448], [57], [58], [25], [26]])
  | 488 => (4, [[456], [480], [448]])
  | 496 => (4, [[464], [480], [448]])
  | _ => (0,[])
def oneSextic2_0Data : OneSexticBoard := ⟨some [], (5, [[58, 450, 456, 464, 480, 11, 22, 44, 49, 449], [26, 448, 35, 46, 52], [42, 19, 28, 54, 452], [50, 14, 25, 43], [56, 27, 30], [38, 41, 51], [57, 60]]), oneSextic2_0Anchor⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem piece0 : ∀ a ∈ [31, 47, 55, 59, 61, 62], oneSexticReplacement 2 0 oneSextic2_0Data a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem piece1 : ∀ a ∈ [451, 453, 454, 457, 458, 460], oneSexticReplacement 2 0 oneSextic2_0Data a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem piece2 : ∀ a ∈ [465, 466, 468, 472, 481, 482], oneSexticReplacement 2 0 oneSextic2_0Data a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem piece3 : ∀ a ∈ [484, 488, 496], oneSexticReplacement 2 0 oneSextic2_0Data a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem oneSextic2_0 : oneSexticChecked 2 0 oneSextic2_0Data := by
  refine ⟨by decide +kernel,?_⟩
  have eq : sexticPentics 2 0 = ([31, 47, 55, 59, 61, 62] ++ ([451, 453, 454, 457, 458, 460] ++ ([465, 466, 468, 472, 481, 482] ++ [484, 488, 496]))) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h|h
  · exact piece0 a h
  · exact piece1 a h
  · exact piece2 a h
  · exact piece3 a h

end UnionClosedBoundary.NineMask
