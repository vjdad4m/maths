import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid8 : ∀ r : Fin 16, (input (128+r.val)).Valid 3 := by decide +kernel
theorem valid9 : ∀ r : Fin 16, (input (144+r.val)).Valid 3 := by decide +kernel
theorem valid10 : ∀ r : Fin 16, (input (160+r.val)).Valid 3 := by decide +kernel
theorem valid11 : ∀ r : Fin 16, (input (176+r.val)).Valid 3 := by decide +kernel
theorem valid12 : ∀ r : Fin 16, (input (192+r.val)).Valid 3 := by decide +kernel
theorem valid13 : ∀ r : Fin 16, (input (208+r.val)).Valid 3 := by decide +kernel
theorem valid14 : ∀ r : Fin 16, (input (224+r.val)).Valid 3 := by decide +kernel
theorem valid15 : ∀ r : Fin 16, (input (240+r.val)).Valid 3 := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
