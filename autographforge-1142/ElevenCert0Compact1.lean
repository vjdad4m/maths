import ElevenCert0CompactData

namespace CubicAttachment.ElevenPort.Cert0Split
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

theorem ins17 : ∀ i : Fin 16,(origin (272+i.val)).Valid 0 ∧ raw (272+i.val)=(origin (272+i.val)).clause 0 := by decide +kernel
theorem ins18 : ∀ i : Fin 16,(origin (288+i.val)).Valid 0 ∧ raw (288+i.val)=(origin (288+i.val)).clause 0 := by decide +kernel
theorem ins19 : ∀ i : Fin 16,(origin (304+i.val)).Valid 0 ∧ raw (304+i.val)=(origin (304+i.val)).clause 0 := by decide +kernel
theorem ins20 : ∀ i : Fin 16,(origin (320+i.val)).Valid 0 ∧ raw (320+i.val)=(origin (320+i.val)).clause 0 := by decide +kernel
theorem ins21 : ∀ i : Fin 16,(origin (336+i.val)).Valid 0 ∧ raw (336+i.val)=(origin (336+i.val)).clause 0 := by decide +kernel
theorem ins22 : ∀ i : Fin 16,(origin (352+i.val)).Valid 0 ∧ raw (352+i.val)=(origin (352+i.val)).clause 0 := by decide +kernel
theorem ins23 : ∀ i : Fin 16,(origin (368+i.val)).Valid 0 ∧ raw (368+i.val)=(origin (368+i.val)).clause 0 := by decide +kernel
theorem ins24 : ∀ i : Fin 16,(origin (384+i.val)).Valid 0 ∧ raw (384+i.val)=(origin (384+i.val)).clause 0 := by decide +kernel
theorem ins25 : ∀ i : Fin 16,(origin (400+i.val)).Valid 0 ∧ raw (400+i.val)=(origin (400+i.val)).clause 0 := by decide +kernel
theorem ins26 : ∀ i : Fin 16,(origin (416+i.val)).Valid 0 ∧ raw (416+i.val)=(origin (416+i.val)).clause 0 := by decide +kernel
theorem ins27 : ∀ i : Fin 16,(origin (432+i.val)).Valid 0 ∧ raw (432+i.val)=(origin (432+i.val)).clause 0 := by decide +kernel
theorem ins28 : ∀ i : Fin 16,(origin (448+i.val)).Valid 0 ∧ raw (448+i.val)=(origin (448+i.val)).clause 0 := by decide +kernel
theorem ins29 : ∀ i : Fin 16,(origin (464+i.val)).Valid 0 ∧ raw (464+i.val)=(origin (464+i.val)).clause 0 := by decide +kernel
theorem ins30 : ∀ i : Fin 16,(origin (480+i.val)).Valid 0 ∧ raw (480+i.val)=(origin (480+i.val)).clause 0 := by decide +kernel
theorem ins31 : ∀ i : Fin 16,(origin (496+i.val)).Valid 0 ∧ raw (496+i.val)=(origin (496+i.val)).clause 0 := by decide +kernel
theorem ins32 : ∀ i : Fin 16,(origin (512+i.val)).Valid 0 ∧ raw (512+i.val)=(origin (512+i.val)).clause 0 := by decide +kernel
theorem ins33 : ∀ i : Fin 16,(origin (528+i.val)).Valid 0 ∧ raw (528+i.val)=(origin (528+i.val)).clause 0 := by decide +kernel

end CubicAttachment.ElevenPort.Cert0Split
