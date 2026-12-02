import SeventeenBridgeWitness0
import SeventeenBridgeWitness1
import SeventeenBridgeWitness2
import SeventeenBridgeWitness3
import SeventeenBridgeWitness4
import BridgeShoreGenericGlue
import BridgeShoreRoot
import EightTwoExitGeometry
import ElevenClassLogic

/-! The five explicit splices of the small rooted shores. -/
namespace CubicAttachment.SeventeenBridge
open Finset SimpleGraph
set_option maxHeartbeats 0

abbrev W := Fin 17

namespace Glue0
private def leftSlot (a : Fin Prisms.p1.size) : W := ⟨a.val,by have h : a.val<9 := a.isLt; omega⟩
private def rightSlot (a : Fin 8) : W := ⟨a.val+9,by omega⟩
private def slot : Sum (Fin Prisms.p1.size) (Fin 8)→W := Sum.elim leftSlot rightSlot
private theorem inj : Function.Injective slot := by decide
private theorem surj : Function.Surjective slot := by decide
private noncomputable def slots : Sum (Fin Prisms.p1.size) (Fin 8) ≃ W := Equiv.ofBijective slot ⟨inj,surj⟩
private theorem left_edges : ∀ a b : Fin Prisms.p1.size,
    W0.G.Adj (leftSlot a) (leftSlot b) ↔ (Prisms.p1.G).Adj a b := by decide
private theorem right_edges : ∀ a b : Fin 8,
    W0.G.Adj (rightSlot a) (rightSlot b) ↔ (EightTwoExit.model (EightTwoExit.rep 1)).Adj a b := by decide
private theorem across_edges : ∀ (a : Fin Prisms.p1.size) (b : Fin 8),
    W0.G.Adj (leftSlot a) (rightSlot b) ↔ a=Prisms.p1.port ∧ b=5 := by decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem glue {A : Finset V} (S : BridgeShore.Split G A)
    (F : G.induce (S.B : Set V) ≃g (Prisms.p1.G))
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g (EightTwoExit.model (EightTwoExit.rep 1)))
    (fa : F ⟨S.a,S.aB⟩=Prisms.p1.port) (eb : E ⟨S.b,S.bRest⟩=5) :
    Nonempty (G.induce (A : Set V) ≃g W0.G) :=
  BridgeShore.generic_gluing G S (Prisms.p1.G) (EightTwoExit.model (EightTwoExit.rep 1)) W0.G
    Prisms.p1.port 5 F E fa eb slots leftSlot rightSlot (fun _=>rfl) (fun _=>rfl)
    left_edges right_edges across_edges

#print axioms glue
end Glue0

namespace Glue1
private def leftSlot (a : Fin Prisms.p1.size) : W := ⟨a.val,by have h : a.val<9 := a.isLt; omega⟩
private def rightSlot (a : Fin 8) : W := ⟨a.val+9,by omega⟩
private def slot : Sum (Fin Prisms.p1.size) (Fin 8)→W := Sum.elim leftSlot rightSlot
private theorem inj : Function.Injective slot := by decide
private theorem surj : Function.Surjective slot := by decide
private noncomputable def slots : Sum (Fin Prisms.p1.size) (Fin 8) ≃ W := Equiv.ofBijective slot ⟨inj,surj⟩
private theorem left_edges : ∀ a b : Fin Prisms.p1.size,
    W1.G.Adj (leftSlot a) (leftSlot b) ↔ (Prisms.p1.G).Adj a b := by decide
private theorem right_edges : ∀ a b : Fin 8,
    W1.G.Adj (rightSlot a) (rightSlot b) ↔ (EightTwoExit.model (EightTwoExit.rep 4)).Adj a b := by decide
private theorem across_edges : ∀ (a : Fin Prisms.p1.size) (b : Fin 8),
    W1.G.Adj (leftSlot a) (rightSlot b) ↔ a=Prisms.p1.port ∧ b=4 := by decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem glue {A : Finset V} (S : BridgeShore.Split G A)
    (F : G.induce (S.B : Set V) ≃g (Prisms.p1.G))
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g (EightTwoExit.model (EightTwoExit.rep 4)))
    (fa : F ⟨S.a,S.aB⟩=Prisms.p1.port) (eb : E ⟨S.b,S.bRest⟩=4) :
    Nonempty (G.induce (A : Set V) ≃g W1.G) :=
  BridgeShore.generic_gluing G S (Prisms.p1.G) (EightTwoExit.model (EightTwoExit.rep 4)) W1.G
    Prisms.p1.port 4 F E fa eb slots leftSlot rightSlot (fun _=>rfl) (fun _=>rfl)
    left_edges right_edges across_edges

#print axioms glue
end Glue1

namespace Glue2
private def leftSlot (a : Fin 11) : W := ⟨a.val,by omega⟩
private def rightSlot (a : Fin 6) : W := ⟨a.val+11,by omega⟩
private def slot : Sum (Fin 11) (Fin 6)→W := Sum.elim leftSlot rightSlot
private theorem inj : Function.Injective slot := by decide
private theorem surj : Function.Surjective slot := by decide
private noncomputable def slots : Sum (Fin 11) (Fin 6) ≃ W := Equiv.ofBijective slot ⟨inj,surj⟩
private theorem left_edges : ∀ a b : Fin 11,
    W2.G.Adj (leftSlot a) (leftSlot b) ↔ (ElevenPort.model 3).Adj a b := by decide
private theorem right_edges : ∀ a b : Fin 6,
    W2.G.Adj (rightSlot a) (rightSlot b) ↔ (SixTwoExit.model 62).Adj a b := by decide
private theorem across_edges : ∀ (a : Fin 11) (b : Fin 6),
    W2.G.Adj (leftSlot a) (rightSlot b) ↔ a=10 ∧ b=4 := by decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem glue {A : Finset V} (S : BridgeShore.Split G A)
    (F : G.induce (S.B : Set V) ≃g (ElevenPort.model 3))
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g (SixTwoExit.model 62))
    (fa : F ⟨S.a,S.aB⟩=10) (eb : E ⟨S.b,S.bRest⟩=4) :
    Nonempty (G.induce (A : Set V) ≃g W2.G) :=
  BridgeShore.generic_gluing G S (ElevenPort.model 3) (SixTwoExit.model 62) W2.G
    10 4 F E fa eb slots leftSlot rightSlot (fun _=>rfl) (fun _=>rfl)
    left_edges right_edges across_edges

#print axioms glue
end Glue2

namespace Glue3
private def leftSlot (a : Fin 11) : W := ⟨a.val,by omega⟩
private def rightSlot (a : Fin 6) : W := ⟨a.val+11,by omega⟩
private def slot : Sum (Fin 11) (Fin 6)→W := Sum.elim leftSlot rightSlot
private theorem inj : Function.Injective slot := by decide
private theorem surj : Function.Surjective slot := by decide
private noncomputable def slots : Sum (Fin 11) (Fin 6) ≃ W := Equiv.ofBijective slot ⟨inj,surj⟩
private theorem left_edges : ∀ a b : Fin 11,
    W3.G.Adj (leftSlot a) (leftSlot b) ↔ (ElevenPort.model 8).Adj a b := by decide
private theorem right_edges : ∀ a b : Fin 6,
    W3.G.Adj (rightSlot a) (rightSlot b) ↔ (SixTwoExit.model 62).Adj a b := by decide
private theorem across_edges : ∀ (a : Fin 11) (b : Fin 6),
    W3.G.Adj (leftSlot a) (rightSlot b) ↔ a=10 ∧ b=4 := by decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem glue {A : Finset V} (S : BridgeShore.Split G A)
    (F : G.induce (S.B : Set V) ≃g (ElevenPort.model 8))
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g (SixTwoExit.model 62))
    (fa : F ⟨S.a,S.aB⟩=10) (eb : E ⟨S.b,S.bRest⟩=4) :
    Nonempty (G.induce (A : Set V) ≃g W3.G) :=
  BridgeShore.generic_gluing G S (ElevenPort.model 8) (SixTwoExit.model 62) W3.G
    10 4 F E fa eb slots leftSlot rightSlot (fun _=>rfl) (fun _=>rfl)
    left_edges right_edges across_edges

#print axioms glue
end Glue3

namespace Glue4
private def leftSlot (a : Fin 11) : W := ⟨a.val,by omega⟩
private def rightSlot (a : Fin 6) : W := ⟨a.val+11,by omega⟩
private def slot : Sum (Fin 11) (Fin 6)→W := Sum.elim leftSlot rightSlot
private theorem inj : Function.Injective slot := by decide
private theorem surj : Function.Surjective slot := by decide
private noncomputable def slots : Sum (Fin 11) (Fin 6) ≃ W := Equiv.ofBijective slot ⟨inj,surj⟩
private theorem left_edges : ∀ a b : Fin 11,
    W4.G.Adj (leftSlot a) (leftSlot b) ↔ (ElevenPort.model 9).Adj a b := by decide
private theorem right_edges : ∀ a b : Fin 6,
    W4.G.Adj (rightSlot a) (rightSlot b) ↔ (SixTwoExit.model 62).Adj a b := by decide
private theorem across_edges : ∀ (a : Fin 11) (b : Fin 6),
    W4.G.Adj (leftSlot a) (rightSlot b) ↔ a=10 ∧ b=4 := by decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem glue {A : Finset V} (S : BridgeShore.Split G A)
    (F : G.induce (S.B : Set V) ≃g (ElevenPort.model 9))
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g (SixTwoExit.model 62))
    (fa : F ⟨S.a,S.aB⟩=10) (eb : E ⟨S.b,S.bRest⟩=4) :
    Nonempty (G.induce (A : Set V) ≃g W4.G) :=
  BridgeShore.generic_gluing G S (ElevenPort.model 9) (SixTwoExit.model 62) W4.G
    10 4 F E fa eb slots leftSlot rightSlot (fun _=>rfl) (fun _=>rfl)
    left_edges right_edges across_edges

#print axioms glue
end Glue4

end CubicAttachment.SeventeenBridge
