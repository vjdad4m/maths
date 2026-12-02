import ElevenCert0CompactData

namespace CubicAttachment.ElevenPort.Cert0Split
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

theorem ins0 : ∀ i : Fin 16,(origin (0+i.val)).Valid 0 ∧ raw (0+i.val)=(origin (0+i.val)).clause 0 := by decide +kernel
theorem ins1 : ∀ i : Fin 16,(origin (16+i.val)).Valid 0 ∧ raw (16+i.val)=(origin (16+i.val)).clause 0 := by decide +kernel
theorem ins2 : ∀ i : Fin 16,(origin (32+i.val)).Valid 0 ∧ raw (32+i.val)=(origin (32+i.val)).clause 0 := by decide +kernel
theorem ins3 : ∀ i : Fin 16,(origin (48+i.val)).Valid 0 ∧ raw (48+i.val)=(origin (48+i.val)).clause 0 := by decide +kernel
theorem ins4 : ∀ i : Fin 16,(origin (64+i.val)).Valid 0 ∧ raw (64+i.val)=(origin (64+i.val)).clause 0 := by decide +kernel
theorem ins5 : ∀ i : Fin 16,(origin (80+i.val)).Valid 0 ∧ raw (80+i.val)=(origin (80+i.val)).clause 0 := by decide +kernel
theorem ins6 : ∀ i : Fin 16,(origin (96+i.val)).Valid 0 ∧ raw (96+i.val)=(origin (96+i.val)).clause 0 := by decide +kernel
theorem ins7 : ∀ i : Fin 16,(origin (112+i.val)).Valid 0 ∧ raw (112+i.val)=(origin (112+i.val)).clause 0 := by decide +kernel
theorem ins8 : ∀ i : Fin 16,(origin (128+i.val)).Valid 0 ∧ raw (128+i.val)=(origin (128+i.val)).clause 0 := by decide +kernel
theorem ins9 : ∀ i : Fin 16,(origin (144+i.val)).Valid 0 ∧ raw (144+i.val)=(origin (144+i.val)).clause 0 := by decide +kernel
theorem ins10 : ∀ i : Fin 16,(origin (160+i.val)).Valid 0 ∧ raw (160+i.val)=(origin (160+i.val)).clause 0 := by decide +kernel
theorem ins11 : ∀ i : Fin 16,(origin (176+i.val)).Valid 0 ∧ raw (176+i.val)=(origin (176+i.val)).clause 0 := by decide +kernel
theorem ins12 : ∀ i : Fin 16,(origin (192+i.val)).Valid 0 ∧ raw (192+i.val)=(origin (192+i.val)).clause 0 := by decide +kernel
theorem ins13 : ∀ i : Fin 16,(origin (208+i.val)).Valid 0 ∧ raw (208+i.val)=(origin (208+i.val)).clause 0 := by decide +kernel
theorem ins14 : ∀ i : Fin 16,(origin (224+i.val)).Valid 0 ∧ raw (224+i.val)=(origin (224+i.val)).clause 0 := by decide +kernel
theorem ins15 : ∀ i : Fin 16,(origin (240+i.val)).Valid 0 ∧ raw (240+i.val)=(origin (240+i.val)).clause 0 := by decide +kernel
theorem ins16 : ∀ i : Fin 16,(origin (256+i.val)).Valid 0 ∧ raw (256+i.val)=(origin (256+i.val)).clause 0 := by decide +kernel

end CubicAttachment.ElevenPort.Cert0Split
