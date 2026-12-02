import ThirteenRup0Input

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins192 : ∀ r : Fin 16, (origin (192*16+r.val)).Valid 0 := by decide +kernel
theorem ins193 : ∀ r : Fin 16, (origin (193*16+r.val)).Valid 0 := by decide +kernel
theorem ins194 : ∀ r : Fin 16, (origin (194*16+r.val)).Valid 0 := by decide +kernel
theorem ins195 : ∀ r : Fin 16, (origin (195*16+r.val)).Valid 0 := by decide +kernel
theorem ins196 : ∀ r : Fin 16, (origin (196*16+r.val)).Valid 0 := by decide +kernel
theorem ins197 : ∀ r : Fin 16, (origin (197*16+r.val)).Valid 0 := by decide +kernel
theorem ins198 : ∀ r : Fin 16, (origin (198*16+r.val)).Valid 0 := by decide +kernel
theorem ins199 : ∀ r : Fin 16, (origin (199*16+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R0
