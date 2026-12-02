import TenPortCert3Data

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem valid32 : ∀ r : Fin 16, (input (512+r.val)).Valid 3 := by decide +kernel
theorem valid33 : ∀ r : Fin 16, (input (528+r.val)).Valid 3 := by decide +kernel
theorem valid34 : ∀ r : Fin 16, (input (544+r.val)).Valid 3 := by decide +kernel
theorem valid35 : ∀ r : Fin 16, (input (560+r.val)).Valid 3 := by decide +kernel
theorem valid36 : ∀ r : Fin 16, (input (576+r.val)).Valid 3 := by decide +kernel
theorem valid37 : ∀ r : Fin 16, (input (592+r.val)).Valid 3 := by decide +kernel
theorem valid38 : ∀ r : Fin 16, (input (608+r.val)).Valid 3 := by decide +kernel

end CubicAttachment.TenTwoExit.Cert3
