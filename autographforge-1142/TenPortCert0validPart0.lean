import TenPortCert0Data

namespace CubicAttachment.TenTwoExit.Cert0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid0 : ∀ r : Fin 16, (input (0+r.val)).Valid 0 := by decide +kernel
theorem valid1 : ∀ r : Fin 16, (input (16+r.val)).Valid 0 := by decide +kernel
theorem valid2 : ∀ r : Fin 16, (input (32+r.val)).Valid 0 := by decide +kernel
theorem valid3 : ∀ r : Fin 16, (input (48+r.val)).Valid 0 := by decide +kernel
theorem valid4 : ∀ r : Fin 16, (input (64+r.val)).Valid 0 := by decide +kernel
theorem valid5 : ∀ r : Fin 16, (input (80+r.val)).Valid 0 := by decide +kernel
theorem valid6 : ∀ r : Fin 16, (input (96+r.val)).Valid 0 := by decide +kernel
theorem valid7 : ∀ r : Fin 16, (input (112+r.val)).Valid 0 := by decide +kernel

end CubicAttachment.TenTwoExit.Cert0
