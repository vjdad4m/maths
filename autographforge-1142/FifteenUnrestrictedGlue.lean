import FifteenUnrestrictedModels
import BridgeShoreGenericGlue
import BridgeShoreRoot
import EightUnrestrictedShore
import EightCommonPortModel
import NinePortUnrestricted

/-! The three gluing patterns in the unrestricted fifteen-vertex census. -/
namespace CubicAttachment.FifteenUnrestricted
open Finset SimpleGraph BridgeShore
set_option maxHeartbeats 0

def fromNine (a : Fin 4) : Model := ⟨a.val,by omega⟩
def fromEight (a : Fin 5) : Model := ⟨a.val+4,by omega⟩
def fromCommon : Model := 9

private abbrev L9 := Fin 9
private abbrev R6 := Fin 6
private abbrev L7 := Fin Prisms.p0.size
private abbrev R8 := Fin 8

private def L96 (a : L9) : W := ⟨a.val,by omega⟩
private def R96 (a : R6) : W := ⟨a.val+9,by omega⟩
private def sum96 : Sum L9 R6→W := Sum.elim L96 R96
private theorem inj96 : Function.Injective sum96 := by decide
private theorem surj96 : Function.Surjective sum96 := by decide
private noncomputable def slots96 : Sum L9 R6 ≃ W := Equiv.ofBijective sum96 ⟨inj96,surj96⟩

private def L78 (a : L7) : W := ⟨a.val,by have lt : a.val<7 := a.isLt; omega⟩
private def R78 (a : R8) : W := ⟨a.val+7,by omega⟩
private def sum78 : Sum L7 R8→W := Sum.elim L78 R78
private theorem inj78 : Function.Injective sum78 := by decide
private theorem surj78 : Function.Surjective sum78 := by decide
private noncomputable def slots78 : Sum L7 R8 ≃ W := Equiv.ofBijective sum78 ⟨inj78,surj78⟩

private theorem left96 (m : Fin 4) : ∀ a b : L9,
    (model (fromNine m)).Adj (L96 a) (L96 b) ↔ (NinePort.model m).Adj a b := by fin_cases m <;> decide
private theorem right96 (m : Fin 4) : ∀ a b : R6,
    (model (fromNine m)).Adj (R96 a) (R96 b) ↔ (SixTwoExit.model 62).Adj a b := by fin_cases m <;> decide
private theorem across96 (m : Fin 4) : ∀ (a : L9) (b : R6),
    (model (fromNine m)).Adj (L96 a) (R96 b) ↔ a=8 ∧ b=4 := by fin_cases m <;> decide

private theorem left78 (m : Fin 5) : ∀ a b : L7,
    (model (fromEight m)).Adj (L78 a) (L78 b) ↔ Prisms.p0.G.Adj a b := by fin_cases m <;> decide
private theorem right78 (m : Fin 5) : ∀ a b : R8,
    (model (fromEight m)).Adj (R78 a) (R78 b) ↔ (EightTwoExit.model (EightTwoExit.rep m)).Adj a b := by fin_cases m <;> decide
private theorem across78 (m : Fin 5) : ∀ (a : L7) (b : R8),
    (model (fromEight m)).Adj (L78 a) (R78 b) ↔ a=Prisms.p0.port ∧ b=EightTwoExit.bridgePort m := by fin_cases m <;> decide

private theorem leftC : ∀ a b : L7,
    (model fromCommon).Adj (L78 a) (L78 b) ↔ Prisms.p0.G.Adj a b := by decide
private theorem rightC : ∀ a b : R8,
    (model fromCommon).Adj (R78 a) (R78 b) ↔ EightCommonPort.model.Adj a b := by decide
private theorem acrossC : ∀ (a : L7) (b : R8),
    (model fromCommon).Adj (L78 a) (R78 b) ↔ a=Prisms.p0.port ∧ b=7 := by decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem glue96 {A : Finset V} (S : Split G A) (m : Fin 4)
    (F : G.induce (S.B : Set V) ≃g NinePort.model m)
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g SixTwoExit.model 62)
    (fa : F ⟨S.a,S.aB⟩=8) (eb : E ⟨S.b,S.bRest⟩=4) :
    Nonempty (G.induce (A : Set V) ≃g model (fromNine m)) :=
  generic_gluing G S (NinePort.model m) (SixTwoExit.model 62) (model (fromNine m))
    8 4 F E fa eb slots96 L96 R96 (fun _=>rfl) (fun _=>rfl)
    (left96 m) (right96 m) (across96 m)

theorem glue78 {A : Finset V} (S : Split G A) (m : Fin 5)
    (F : G.induce (S.B : Set V) ≃g Prisms.p0.G)
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g EightTwoExit.model (EightTwoExit.rep m))
    (fa : F ⟨S.a,S.aB⟩=Prisms.p0.port) (eb : E ⟨S.b,S.bRest⟩=EightTwoExit.bridgePort m) :
    Nonempty (G.induce (A : Set V) ≃g model (fromEight m)) :=
  generic_gluing G S Prisms.p0.G (EightTwoExit.model (EightTwoExit.rep m)) (model (fromEight m))
    Prisms.p0.port (EightTwoExit.bridgePort m) F E fa eb slots78 L78 R78 (fun _=>rfl) (fun _=>rfl)
    (left78 m) (right78 m) (across78 m)

theorem glueShared {A : Finset V} (S : Split G A)
    (F : G.induce (S.B : Set V) ≃g Prisms.p0.G)
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g EightCommonPort.model)
    (fa : F ⟨S.a,S.aB⟩=Prisms.p0.port) (eb : E ⟨S.b,S.bRest⟩=7) :
    Nonempty (G.induce (A : Set V) ≃g model fromCommon) :=
  generic_gluing G S Prisms.p0.G EightCommonPort.model (model fromCommon)
    Prisms.p0.port 7 F E fa eb slots78 L78 R78 (fun _=>rfl) (fun _=>rfl) leftC rightC acrossC

def embedNine (m : Fin 4) : NinePort.model m ↪g model (fromNine m) where
  toEmbedding := ⟨L96,by intro a b h; exact Fin.ext (congrArg (fun x : W => x.val) h)⟩
  map_rel_iff' := left96 m _ _

def embedSeven (m : Fin 5) : Prisms.p0.G ↪g model (fromEight m) where
  toEmbedding := ⟨L78,by intro a b h; exact Fin.ext (congrArg (fun x : W => x.val) h)⟩
  map_rel_iff' := left78 m _ _

def embedSevenCommon : Prisms.p0.G ↪g model fromCommon where
  toEmbedding := ⟨L78,by intro a b h; exact Fin.ext (congrArg (fun x : W => x.val) h)⟩
  map_rel_iff' := leftC _ _

#print axioms glue96
#print axioms glue78
#print axioms glueShared
end CubicAttachment.FifteenUnrestricted
