import ThirteenRup1Input

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins112 : ∀ r : Fin 16, (origin (112*16+r.val)).Valid 1 := by decide +kernel
theorem ins113 : ∀ r : Fin 16, (origin (113*16+r.val)).Valid 1 := by decide +kernel
theorem ins114 : ∀ r : Fin 16, (origin (114*16+r.val)).Valid 1 := by decide +kernel
theorem ins115 : ∀ r : Fin 16, (origin (115*16+r.val)).Valid 1 := by decide +kernel
theorem ins116 : ∀ r : Fin 16, (origin (116*16+r.val)).Valid 1 := by decide +kernel
theorem ins117 : ∀ r : Fin 16, (origin (117*16+r.val)).Valid 1 := by decide +kernel
theorem ins118 : ∀ r : Fin 16, (origin (118*16+r.val)).Valid 1 := by decide +kernel
theorem ins119 : ∀ r : Fin 16, (origin (119*16+r.val)).Valid 1 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
