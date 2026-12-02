import ThirteenRup1Input

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins80 : ∀ r : Fin 16, (origin (80*16+r.val)).Valid 1 := by decide +kernel
theorem ins81 : ∀ r : Fin 16, (origin (81*16+r.val)).Valid 1 := by decide +kernel
theorem ins82 : ∀ r : Fin 16, (origin (82*16+r.val)).Valid 1 := by decide +kernel
theorem ins83 : ∀ r : Fin 16, (origin (83*16+r.val)).Valid 1 := by decide +kernel
theorem ins84 : ∀ r : Fin 16, (origin (84*16+r.val)).Valid 1 := by decide +kernel
theorem ins85 : ∀ r : Fin 16, (origin (85*16+r.val)).Valid 1 := by decide +kernel
theorem ins86 : ∀ r : Fin 16, (origin (86*16+r.val)).Valid 1 := by decide +kernel
theorem ins87 : ∀ r : Fin 16, (origin (87*16+r.val)).Valid 1 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R1
