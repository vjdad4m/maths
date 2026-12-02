import ThirteenRup2Input

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ins56 : ∀ r : Fin 16, (origin (56*16+r.val)).Valid 2 := by decide +kernel
theorem ins57 : ∀ r : Fin 16, (origin (57*16+r.val)).Valid 2 := by decide +kernel
theorem ins58 : ∀ r : Fin 16, (origin (58*16+r.val)).Valid 2 := by decide +kernel
theorem ins59 : ∀ r : Fin 16, (origin (59*16+r.val)).Valid 2 := by decide +kernel
theorem ins60 : ∀ r : Fin 16, (origin (60*16+r.val)).Valid 2 := by decide +kernel
theorem ins61 : ∀ r : Fin 16, (origin (61*16+r.val)).Valid 2 := by decide +kernel
theorem ins62 : ∀ r : Fin 16, (origin (62*16+r.val)).Valid 2 := by decide +kernel
theorem ins63 : ∀ r : Fin 16, (origin (63*16+r.val)).Valid 2 := by decide +kernel

end CubicAttachment.ThirteenPort.Normalize.R2
