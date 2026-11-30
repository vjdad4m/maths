import CardinalityNineOneSeptOuterSixesBoard

namespace UnionClosedBoundary.NineMask

private def outer444Pair : ℕ → Option SeptFiveWitness
  | 461 => some (12, [[371, 497, 498, 52, 329, 378], [115, 432, 325, 374], [369, 118, 388], [370, 449, 117, 377], [113, 392], [114, 373, 436, 453], [304, 119], [321, 122, 440], [56, 457], [69, 312], [73, 308], [121], [123]])
  | 349 => some (33, [[284, 98], [28, 354], [268, 114, 486, 490], [276, 106, 498], [280, 102], [69, 362, 374, 432], [73, 358, 378], [77, 366, 416], [81, 420], [85, 370, 436], [89, 424], [93], [110, 321, 428], [118, 325, 482], [122, 329, 440], [126], [333], [337], [341], [345]])
  | 125 => some (380, [[67, 396], [451, 28], [71, 392, 467, 483], [75, 388], [83, 416, 455, 459], [99, 400], [323, 44], [449, 52], [450, 56], [69, 408, 482], [70, 424, 465], [73, 404], [74, 420], [81, 454], [82, 453], [97, 458], [98, 457], [322], [77, 338, 481], [78, 339], [79, 354], [85, 330, 432], [86, 331], [87, 355, 466], [89, 326], [90, 327], [91], [101], [102], [103], [105], [106], [107], [113], [114], [115]])
  | 455 => some (4, [[123, 377, 378, 440, 451], [121, 323], [122, 449], [312, 450], [56], [67], [321], [322]])
  | 335 => some (23, [[440, 329, 114, 497], [312, 67, 498], [330, 432, 121], [56, 323], [73, 308, 378], [74, 316, 369], [268, 113], [304, 75], [321, 60], [322, 377], [52, 333], [69, 370, 436], [70], [77], [78], [122, 326], [325], [331], [334]])
  | 95 => some (47, [[432, 83], [81, 498, 436], [82, 497, 440], [304], [416, 85], [369, 482, 86], [370, 481, 89], [90, 308], [113, 420], [114, 424], [312, 67], [353, 28], [354], [52], [56], [69], [70], [73], [74], [97], [98], [292], [296]])
  | _ => none
private def outer444Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data444 : SeptOuterBoard := ⟨outer444Pair,outer444Mixed⟩

private def outer380Pair : ℕ → Option SeptFiveWitness
  | 413 => some (12, [[371, 483, 497, 498, 100, 363, 393, 490], [115, 481, 276, 359, 486], [355, 401, 116, 485], [482, 103, 372, 389], [99, 280, 489], [368, 107, 409], [112, 405], [352, 119], [385, 120], [104], [123, 360], [356], [376]])
  | 399 => some (4, [[123, 371, 497, 498, 376, 395], [115, 267], [120, 387], [368, 393], [394, 112], [11], [259], [385], [386]])
  | 287 => some (29, [[482, 7, 363, 364, 485, 489], [352], [483, 486, 490, 498, 11, 359, 371, 497], [355, 108], [481, 19, 372], [99, 268], [356, 107, 275], [360, 103], [368, 263], [100, 267], [104], [112], [259, 116], [115, 276], [120], [280], [376]])
  | 63 => some (69, [[56, 474, 490, 498], [59, 376, 458], [466, 27, 360], [482, 43, 344], [51, 450], [60], [120], [368, 11], [19], [28], [35], [44], [52], [88], [104], [112], [328], [336], [352]])
  | _ => none
private def outer380Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data380 : SeptOuterBoard := ⟨outer380Pair,outer380Mixed⟩

private def outer413Pair : ℕ → Option SeptFiveWitness
  | 492 => some (12, [[371, 497, 498, 21, 360, 374], [115, 401, 356, 377, 378], [369, 118, 388], [370, 25, 373], [113, 392], [114, 277, 484], [480, 117, 281], [273, 119], [352, 123, 409], [100, 405], [104], [121, 488], [122]])
  | 380 => some (12, [[371, 483, 497, 498, 100, 363, 393, 490], [115, 481, 276, 359, 486], [355, 401, 116, 485], [482, 103, 372, 389], [99, 280, 489], [368, 107, 409], [112, 405], [352, 119], [385, 120], [104], [123, 360], [356], [376]])
  | 486 => some (4, [[123, 377, 378, 504, 409, 482], [121, 354, 408], [122, 281, 480], [376], [120], [25], [98], [280], [352]])
  | 366 => some (12, [[371, 497, 498, 21, 358, 500], [115, 496, 277, 377], [369, 102, 404], [113, 362, 408], [354, 401, 117], [98, 281, 373], [273, 106, 504], [352, 119, 405], [400, 121], [25, 356], [100], [104, 409], [123, 360]])
  | 126 => some (44, [[401, 371, 483, 498], [273, 482], [385, 115], [400, 355], [497, 405, 99], [369, 409], [481, 114, 277], [496, 281], [113, 389], [353, 404], [393, 98], [408, 97], [480, 21], [25], [112], [261], [265], [388], [392]])
  | 485 => some (4, [[123, 377, 378, 504, 409, 481], [121, 408], [122, 281, 480], [376, 385], [120], [353], [25], [97], [280], [352]])
  | 365 => some (4, [[123, 371, 378, 497, 498, 504, 361, 409], [115, 496, 265], [122, 353, 408], [370, 105, 401], [114], [360], [97], [104], [352], [400]])
  | 125 => some (36, [[409, 97, 378, 490, 498, 504], [393, 98, 497], [401, 99, 488], [408, 105, 370, 483], [25, 354, 489], [385, 106, 371], [392, 107], [400, 115, 362], [13, 355], [21, 480], [28, 496], [29], [104, 389], [112, 363, 396], [113, 388], [114, 404, 481], [120, 412], [121, 482], [122], [123], [397], [405]])
  | 483 => some (1, [[126, 380, 354], [124, 412, 480], [482], [284, 98], [28], [352]])
  | 359 => some (12, [[355, 25, 378, 504], [99, 280], [353, 122, 408], [354, 121, 409], [97], [98, 281], [352, 123], [100, 377], [101, 376], [102], [103], [120, 261], [356], [357], [358]])
  | 111 => some (20, [[107, 273, 378, 498, 504], [99, 280, 497], [105, 370, 401], [106, 281, 371, 496], [97, 408], [98, 377, 409], [104], [13, 368], [25], [100], [101, 376], [102, 369], [103, 400], [108], [109], [110], [112], [113], [114], [115], [120], [121], [122], [123]])
  | _ => none
private def outer413Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data413 : SeptOuterBoard := ⟨outer413Pair,outer413Mixed⟩

private def outer317Pair : ℕ → Option SeptFiveWitness
  | 476 => some (36, [[472, 41, 370, 483, 490, 497], [456, 49, 363, 378, 498], [464, 57, 355, 489], [280, 99], [448, 107, 313, 371], [28, 354], [98, 284], [106, 276, 481], [114, 268], [115, 297, 452], [122, 289], [123, 305, 362], [460, 482], [468]])
  | 462 => some (12, [[371, 497, 498, 52, 330, 504], [115, 496, 309, 326], [370, 53, 452], [114, 313, 456], [305, 450, 118, 378], [49, 374, 454, 500], [304, 119], [322, 57], [448, 122], [56, 458], [70, 312], [74, 308], [123]])
  | 350 => some (34, [[284, 480], [28, 484, 504], [268, 481, 500], [276, 485, 488, 497], [280, 489, 492], [37, 330, 496], [41, 326], [45, 322], [49, 342], [53, 338], [57, 346], [61], [70, 297], [74, 293], [78, 289], [82, 309], [86, 305], [90, 313], [94], [301, 334]])
  | 126 => some (93, [[482, 293], [450, 297], [480], [98], [289, 486, 490, 498], [448], [483, 454, 488, 114], [355, 458, 484, 56], [451, 496, 102], [466, 481, 106], [99, 452], [305, 456], [323, 44], [449, 52], [464, 37], [41], [49], [67], [70], [74], [82], [261], [265], [273]])
  | 461 => some (4, [[123, 371, 378, 497, 498, 504, 313, 457], [115, 496, 265], [122, 305, 456], [370, 57, 449], [114], [312], [49], [56], [304], [448]])
  | 455 => some (3, [[504, 316, 452], [60, 448, 378], [312, 70], [56, 326], [57, 322], [61], [122, 313, 449], [126], [261], [450], [453], [454]])
  | 335 => some (15, [[496, 53, 323, 374], [304], [497, 498, 500, 504, 67], [370, 57], [114, 261], [305, 70, 378], [308, 74, 371], [312, 115, 326], [49, 330], [52], [56], [322, 60], [118, 268], [122, 265], [309], [313], [316]])
  | 95 => some (39, [[504, 90, 289, 490, 498], [488, 25, 370, 497], [496, 28, 362, 492], [312, 67, 484, 489], [480, 13], [56, 481, 500], [74, 305], [82, 297], [296, 83], [304, 75], [21, 354], [29], [41, 378, 482], [44], [49], [52], [57], [60], [70, 316], [78, 308], [86, 300], [91, 313], [94, 292], [98], [106], [114], [122]])
  | _ => none
private def outer317Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data317 : SeptOuterBoard := ⟨outer317Pair,outer317Mixed⟩

private def outer399Pair : ℕ → Option SeptFiveWitness
  | 500 => some (4, [[123, 377, 378, 395, 496], [121, 267], [122, 393], [368, 394], [11], [112], [265], [266]])
  | 380 => some (4, [[123, 371, 497, 498, 376, 395], [115, 267], [120, 387], [368, 393], [394, 112], [11], [259], [385], [386]])
  | 497 => some (1, [[126, 380, 270], [124, 496, 396], [398], [368, 14], [112], [268]])
  | 373 => some (3, [[504, 372, 396], [116, 392, 378], [368, 14], [112, 270], [113, 266], [117], [122, 369, 393], [126], [261], [394], [397], [398]])
  | 125 => some (5, [[378, 498, 504, 394, 113], [122, 496, 259, 374], [370, 392, 121, 497], [114, 267], [120, 386, 371, 500], [112, 270], [266, 115], [11], [14], [116, 385], [118, 387], [123, 393], [124, 262], [126], [388], [390], [395], [396], [398]])
  | 371 => some (1, [[126, 380, 370, 270], [124, 396], [398], [114, 268], [368, 14], [112]])
  | 119 => some (5, [[378, 504, 394, 113], [122, 392, 377, 380], [376, 11], [114, 265], [120, 267], [112, 270], [266, 115], [14], [116, 396], [118, 268], [121, 393], [123, 395], [124], [126], [398]])
  | _ => none
private def outer399Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data399 : SeptOuterBoard := ⟨outer399Pair,outer399Mixed⟩

private def outer287Pair : ℕ → Option SeptFiveWitness
  | 492 => some (20, [[488, 19, 377, 378, 497, 498], [360, 27, 371], [480, 25], [104, 275], [352, 123, 283], [26, 356], [100, 281], [108, 273], [113, 268], [114, 364], [115, 282], [121, 274], [122, 369], [370, 484]])
  | 380 => some (29, [[482, 7, 363, 364, 485, 489], [352], [483, 486, 490, 498, 11, 359, 371, 497], [355, 108], [481, 19, 372], [99, 268], [356, 107, 275], [360, 103], [368, 263], [100, 267], [104], [112], [259, 116], [115, 276], [120], [280], [376]])
  | 485 => some (4, [[123, 377, 378, 504, 283, 481], [121, 282, 480], [122, 281], [376, 27], [120], [353, 26], [25], [97], [280], [352]])
  | 365 => some (15, [[496, 19, 357, 374], [352], [497, 498, 500, 504, 115], [370, 101], [114, 261], [353, 22, 378], [356, 26, 371], [360, 118, 275], [97, 278], [100, 282], [104], [274, 105], [108], [122, 265], [268], [361], [364]])
  | 125 => some (38, [[25, 489, 497, 504], [121, 283, 481], [488, 27], [496, 105, 275], [29], [113, 267], [120, 259], [282, 480], [11], [13], [19], [21], [26], [28], [97], [104], [112], [266], [274]])
  | 483 => some (1, [[126, 380, 286, 354], [124, 480], [482], [30, 352], [284, 98], [28]])
  | 359 => some (11, [[356, 504], [100], [352], [380, 357], [124, 358], [376, 101], [102, 284], [120, 261], [353, 28], [354], [97], [98], [262], [280]])
  | 111 => some (28, [[99, 497, 498], [97], [98], [371, 103, 496], [107, 369], [115], [370, 101], [102, 275], [105, 274], [106, 273], [113], [114], [368, 7], [11], [19], [100], [104], [112]])
  | _ => none
private def outer287Mixed (_ : ℕ) : Option SeptFiveWitness := none
private def data287 : SeptOuterBoard := ⟨outer287Pair,outer287Mixed⟩

def septOuter2_1Data : ℕ → SeptOuterBoard
  | 444 => data444
  | 380 => data380
  | 413 => data413
  | 317 => data317
  | 399 => data399
  | 287 => data287
  | _ => ⟨fun _ => none,fun _ => none⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair444_0 : ∀ b ∈ [461, 349, 125, 455, 335, 95], checkSeptPair 2 1 444 b (septOuter2_1Data 444) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix444 : ∀ y ∈ eligibleInnerMarkings 2 1 444, checkSeptMixed 2 1 444 y (septOuter2_1Data 444) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert444 : septOuterCheckedAt 2 1 444 (septOuter2_1Data 444) := by
  refine ⟨?_,mix444⟩
  have eq : secondSexticAnchors 2 1 444 = [461, 349, 125, 455, 335, 95] := by decide +kernel
  intro b hb
  rw [eq] at hb
  exact pair444_0 b hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair380_0 : ∀ b ∈ [413, 399, 287, 63], checkSeptPair 2 1 380 b (septOuter2_1Data 380) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix380 : ∀ y ∈ eligibleInnerMarkings 2 1 380, checkSeptMixed 2 1 380 y (septOuter2_1Data 380) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert380 : septOuterCheckedAt 2 1 380 (septOuter2_1Data 380) := by
  refine ⟨?_,mix380⟩
  have eq : secondSexticAnchors 2 1 380 = [413, 399, 287, 63] := by decide +kernel
  intro b hb
  rw [eq] at hb
  exact pair380_0 b hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair413_0 : ∀ b ∈ [492, 380, 486, 366, 126, 485], checkSeptPair 2 1 413 b (septOuter2_1Data 413) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair413_1 : ∀ b ∈ [365, 125, 483, 359, 111], checkSeptPair 2 1 413 b (septOuter2_1Data 413) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix413 : ∀ y ∈ eligibleInnerMarkings 2 1 413, checkSeptMixed 2 1 413 y (septOuter2_1Data 413) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert413 : septOuterCheckedAt 2 1 413 (septOuter2_1Data 413) := by
  refine ⟨?_,mix413⟩
  have eq : secondSexticAnchors 2 1 413 = ([492, 380, 486, 366, 126, 485] ++ [365, 125, 483, 359, 111]) := by decide +kernel
  intro b hb
  rw [eq] at hb
  simp only [List.mem_append] at hb
  rcases hb with h|h
  · exact pair413_0 b h
  · exact pair413_1 b h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair317_0 : ∀ b ∈ [476, 462, 350, 126, 461, 455], checkSeptPair 2 1 317 b (septOuter2_1Data 317) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair317_1 : ∀ b ∈ [335, 95], checkSeptPair 2 1 317 b (septOuter2_1Data 317) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix317 : ∀ y ∈ eligibleInnerMarkings 2 1 317, checkSeptMixed 2 1 317 y (septOuter2_1Data 317) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert317 : septOuterCheckedAt 2 1 317 (septOuter2_1Data 317) := by
  refine ⟨?_,mix317⟩
  have eq : secondSexticAnchors 2 1 317 = ([476, 462, 350, 126, 461, 455] ++ [335, 95]) := by decide +kernel
  intro b hb
  rw [eq] at hb
  simp only [List.mem_append] at hb
  rcases hb with h|h
  · exact pair317_0 b h
  · exact pair317_1 b h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair399_0 : ∀ b ∈ [500, 380, 497, 373, 125, 371], checkSeptPair 2 1 399 b (septOuter2_1Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair399_1 : ∀ b ∈ [119], checkSeptPair 2 1 399 b (septOuter2_1Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix399 : ∀ y ∈ eligibleInnerMarkings 2 1 399, checkSeptMixed 2 1 399 y (septOuter2_1Data 399) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert399 : septOuterCheckedAt 2 1 399 (septOuter2_1Data 399) := by
  refine ⟨?_,mix399⟩
  have eq : secondSexticAnchors 2 1 399 = ([500, 380, 497, 373, 125, 371] ++ [119]) := by decide +kernel
  intro b hb
  rw [eq] at hb
  simp only [List.mem_append] at hb
  rcases hb with h|h
  · exact pair399_0 b h
  · exact pair399_1 b h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair287_0 : ∀ b ∈ [492, 380, 485, 365, 125, 483], checkSeptPair 2 1 287 b (septOuter2_1Data 287) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem pair287_1 : ∀ b ∈ [359, 111], checkSeptPair 2 1 287 b (septOuter2_1Data 287) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem mix287 : ∀ y ∈ eligibleInnerMarkings 2 1 287, checkSeptMixed 2 1 287 y (septOuter2_1Data 287) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem cert287 : septOuterCheckedAt 2 1 287 (septOuter2_1Data 287) := by
  refine ⟨?_,mix287⟩
  have eq : secondSexticAnchors 2 1 287 = ([492, 380, 485, 365, 125, 483] ++ [359, 111]) := by decide +kernel
  intro b hb
  rw [eq] at hb
  simp only [List.mem_append] at hb
  rcases hb with h|h
  · exact pair287_0 b h
  · exact pair287_1 b h

theorem septOuterCheck2_1 : septOuterChecked 2 1 septOuter2_1Data := by
  have eq : firstOuterSixes 2 1 = [444, 380, 413, 317, 399, 287] := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert444
  · exact cert380
  · exact cert413
  · exact cert317
  · exact cert399
  · exact cert287

end UnionClosedBoundary.NineMask
