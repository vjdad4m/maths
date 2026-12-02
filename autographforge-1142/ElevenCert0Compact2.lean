import ElevenCert0CompactData

namespace CubicAttachment.ElevenPort.Cert0Split
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

theorem ins34 : ∀ i : Fin 16,(origin (544+i.val)).Valid 0 ∧ raw (544+i.val)=(origin (544+i.val)).clause 0 := by decide +kernel
theorem ins35 : ∀ i : Fin 16,(origin (560+i.val)).Valid 0 ∧ raw (560+i.val)=(origin (560+i.val)).clause 0 := by decide +kernel
theorem ins36 : ∀ i : Fin 16,(origin (576+i.val)).Valid 0 ∧ raw (576+i.val)=(origin (576+i.val)).clause 0 := by decide +kernel
theorem ins37 : ∀ i : Fin 16,(origin (592+i.val)).Valid 0 ∧ raw (592+i.val)=(origin (592+i.val)).clause 0 := by decide +kernel
theorem ins38 : ∀ i : Fin 16,(origin (608+i.val)).Valid 0 ∧ raw (608+i.val)=(origin (608+i.val)).clause 0 := by decide +kernel
theorem ins39 : ∀ i : Fin 16,(origin (624+i.val)).Valid 0 ∧ raw (624+i.val)=(origin (624+i.val)).clause 0 := by decide +kernel
theorem ins40 : ∀ i : Fin 16,(origin (640+i.val)).Valid 0 ∧ raw (640+i.val)=(origin (640+i.val)).clause 0 := by decide +kernel
theorem ins41 : ∀ i : Fin 16,(origin (656+i.val)).Valid 0 ∧ raw (656+i.val)=(origin (656+i.val)).clause 0 := by decide +kernel
theorem ins42 : ∀ i : Fin 16,(origin (672+i.val)).Valid 0 ∧ raw (672+i.val)=(origin (672+i.val)).clause 0 := by decide +kernel
theorem ins43 : ∀ i : Fin 16,(origin (688+i.val)).Valid 0 ∧ raw (688+i.val)=(origin (688+i.val)).clause 0 := by decide +kernel
theorem ins44 : ∀ i : Fin 16,(origin (704+i.val)).Valid 0 ∧ raw (704+i.val)=(origin (704+i.val)).clause 0 := by decide +kernel
theorem ins45 : ∀ i : Fin 16,(origin (720+i.val)).Valid 0 ∧ raw (720+i.val)=(origin (720+i.val)).clause 0 := by decide +kernel
theorem ins46 : ∀ i : Fin 16,(origin (736+i.val)).Valid 0 ∧ raw (736+i.val)=(origin (736+i.val)).clause 0 := by decide +kernel
theorem ins47 : ∀ i : Fin 8,(origin (752+i.val)).Valid 0 ∧ raw (752+i.val)=(origin (752+i.val)).clause 0 := by decide +kernel
theorem steps0 : ∀ i : Fin 16,RupLite.checks P (0+i.val)=true := by decide +kernel
theorem steps1 : ∀ i : Fin 16,RupLite.checks P (16+i.val)=true := by decide +kernel
theorem steps2 : ∀ i : Fin 16,RupLite.checks P (32+i.val)=true := by decide +kernel

end CubicAttachment.ElevenPort.Cert0Split
