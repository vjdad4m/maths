import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid16 : ∀ r : Fin 16, (input (256+r.val)).Valid 3 := by decide +kernel
theorem valid17 : ∀ r : Fin 16, (input (272+r.val)).Valid 3 := by decide +kernel
theorem valid18 : ∀ r : Fin 16, (input (288+r.val)).Valid 3 := by decide +kernel
theorem valid19 : ∀ r : Fin 16, (input (304+r.val)).Valid 3 := by decide +kernel
theorem valid20 : ∀ r : Fin 16, (input (320+r.val)).Valid 3 := by decide +kernel
theorem valid21 : ∀ r : Fin 16, (input (336+r.val)).Valid 3 := by decide +kernel
theorem valid22 : ∀ r : Fin 16, (input (352+r.val)).Valid 3 := by decide +kernel
theorem valid23 : ∀ r : Fin 16, (input (368+r.val)).Valid 3 := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
