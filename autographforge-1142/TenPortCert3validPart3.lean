import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid24 : ∀ r : Fin 16, (input (384+r.val)).Valid 3 := by decide +kernel
theorem valid25 : ∀ r : Fin 16, (input (400+r.val)).Valid 3 := by decide +kernel
theorem valid26 : ∀ r : Fin 16, (input (416+r.val)).Valid 3 := by decide +kernel
theorem valid27 : ∀ r : Fin 16, (input (432+r.val)).Valid 3 := by decide +kernel
theorem valid28 : ∀ r : Fin 16, (input (448+r.val)).Valid 3 := by decide +kernel
theorem valid29 : ∀ r : Fin 16, (input (464+r.val)).Valid 3 := by decide +kernel
theorem valid30 : ∀ r : Fin 16, (input (480+r.val)).Valid 3 := by decide +kernel
theorem valid31 : ∀ r : Fin 16, (input (496+r.val)).Valid 3 := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
