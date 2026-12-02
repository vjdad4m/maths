import NineteenBridgeModels
import BridgeShoreGenericGlue
import BridgeShoreRoot
import TenPortRooted
import TenCommonPortModel
import ThirteenModels
import ElevenClassLogic
import EightTwoExitGeometry

/-! The four ways to assemble the nineteen-vertex models from small rooted shores. -/
namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph BridgeShore
set_option maxHeartbeats 0

def fromTen (i : TenTwoExit.RootedModel) : Model := ⟨i.val,by omega⟩
def fromCommon : Model := 11
def fromEleven (i : Fin 3) (j : Fin 2) : Model := ⟨12+2*i.val+j.val,by omega⟩
def fromThirteen (i : ThirteenPort.Model) : Model := ⟨18+i.val,by omega⟩
def elevenIndex : Fin 3 → ElevenPort.Model := ![3,8,9]
def eightIndex : Fin 2 → Fin 5 := ![1,4]
def eightBridge : Fin 2 → EightTwoExit.V := ![5,4]

private def slots {n r : ℕ} (h : n+r=19) : Sum (Fin n) (Fin r) ≃ W :=
  finSumFinEquiv.trans (finCongr h)
private def L {n r : ℕ} (h : n+r=19) (a : Fin n) : W := slots h (.inl a)
private def R {n r : ℕ} (h : n+r=19) (a : Fin r) : W := slots h (.inr a)

private theorem h910 : Prisms.p1.size+10=19 := rfl
private theorem h118 : 11+8=19 := rfl
private theorem h136 : 13+6=19 := rfl

private theorem left910 (i : TenTwoExit.RootedModel) : ∀ a b : Fin Prisms.p1.size,
    (model (fromTen i)).Adj (L h910 a) (L h910 b) ↔ Prisms.p1.G.Adj a b := by fin_cases i <;> decide
private theorem right910 (i : TenTwoExit.RootedModel) : ∀ a b : TenTwoExit.V,
    (model (fromTen i)).Adj (R h910 a) (R h910 b) ↔
      (TenTwoExit.rep (TenTwoExit.rootedIndex i)).Adj a b := by fin_cases i <;> decide
private theorem across910 (i : TenTwoExit.RootedModel) : ∀ a : Fin Prisms.p1.size,∀ b : TenTwoExit.V,
    (model (fromTen i)).Adj (L h910 a) (R h910 b) ↔
      a=Prisms.p1.port ∧ b=TenTwoExit.rootedBridge i := by fin_cases i <;> decide

private theorem leftC : ∀ a b : Fin Prisms.p1.size,
    (model fromCommon).Adj (L h910 a) (L h910 b) ↔ Prisms.p1.G.Adj a b := by decide
private theorem rightC : ∀ a b : TenCommonPort.W,
    (model fromCommon).Adj (R h910 a) (R h910 b) ↔ TenCommonPort.model.Adj a b := by decide
private theorem acrossC : ∀ a : Fin Prisms.p1.size,∀ b : TenCommonPort.W,
    (model fromCommon).Adj (L h910 a) (R h910 b) ↔ a=Prisms.p1.port ∧ b=9 := by decide

private theorem left118 (i : Fin 3) (j : Fin 2) : ∀ a b : ElevenPort.V,
    (model (fromEleven i j)).Adj (L h118 a) (L h118 b)↔(ElevenPort.model (elevenIndex i)).Adj a b := by
  fin_cases i <;> fin_cases j <;> decide
private theorem right118 (i : Fin 3) (j : Fin 2) : ∀ a b : EightTwoExit.V,
    (model (fromEleven i j)).Adj (R h118 a) (R h118 b)↔
      (EightTwoExit.model (EightTwoExit.rep (eightIndex j))).Adj a b := by
  fin_cases i <;> fin_cases j <;> decide
private theorem across118 (i : Fin 3) (j : Fin 2) : ∀ a : ElevenPort.V,∀ b : EightTwoExit.V,
    (model (fromEleven i j)).Adj (L h118 a) (R h118 b)↔a=10∧b=eightBridge j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem left136 (i : ThirteenPort.Model) : ∀ a b : ThirteenPort.V,
    (model (fromThirteen i)).Adj (L h136 a) (L h136 b) ↔ (ThirteenPort.model i).Adj a b := by
  fin_cases i <;> decide
private theorem right136 (i : ThirteenPort.Model) : ∀ a b : SixTwoExit.V,
    (model (fromThirteen i)).Adj (R h136 a) (R h136 b) ↔ (SixTwoExit.model 62).Adj a b := by
  fin_cases i <;> decide
private theorem across136 (i : ThirteenPort.Model) : ∀ a : ThirteenPort.V,∀ b : SixTwoExit.V,
    (model (fromThirteen i)).Adj (L h136 a) (R h136 b) ↔ a=12∧b=4 := by
  fin_cases i <;> decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem glue910 {A : Finset V} (S : Split G A) (i : TenTwoExit.RootedModel)
    (F : G.induce (S.B : Set V) ≃g Prisms.p1.G)
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g TenTwoExit.rep (TenTwoExit.rootedIndex i))
    (fa : F ⟨S.a,S.aB⟩=Prisms.p1.port) (eb : E ⟨S.b,S.bRest⟩=TenTwoExit.rootedBridge i) :
    Nonempty (G.induce (A : Set V) ≃g model (fromTen i)) :=
  generic_gluing G S _ _ _ _ _ F E fa eb (slots h910) (L h910) (R h910) (fun _=>rfl) (fun _=>rfl)
    (left910 i) (right910 i) (across910 i)

theorem glueShared {A : Finset V} (S : Split G A)
    (F : G.induce (S.B : Set V) ≃g Prisms.p1.G)
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g TenCommonPort.model)
    (fa : F ⟨S.a,S.aB⟩=Prisms.p1.port) (eb : E ⟨S.b,S.bRest⟩=9) :
    Nonempty (G.induce (A : Set V) ≃g model fromCommon) :=
  generic_gluing G S _ _ _ _ _ F E fa eb (slots h910) (L h910) (R h910) (fun _=>rfl) (fun _=>rfl)
    leftC rightC acrossC

theorem glue118 {A : Finset V} (S : Split G A) (i : Fin 3) (j : Fin 2)
    (F : G.induce (S.B : Set V) ≃g ElevenPort.model (elevenIndex i))
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g EightTwoExit.model (EightTwoExit.rep (eightIndex j)))
    (fa : F ⟨S.a,S.aB⟩=10) (eb : E ⟨S.b,S.bRest⟩=eightBridge j) :
    Nonempty (G.induce (A : Set V) ≃g model (fromEleven i j)) :=
  generic_gluing G S _ _ _ _ _ F E fa eb (slots h118) (L h118) (R h118) (fun _=>rfl) (fun _=>rfl)
    (left118 i j) (right118 i j) (across118 i j)

theorem glue136 {A : Finset V} (S : Split G A) (i : ThirteenPort.Model)
    (F : G.induce (S.B : Set V) ≃g ThirteenPort.model i)
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g SixTwoExit.model 62)
    (fa : F ⟨S.a,S.aB⟩=12) (eb : E ⟨S.b,S.bRest⟩=4) :
    Nonempty (G.induce (A : Set V) ≃g model (fromThirteen i)) :=
  generic_gluing G S _ _ _ _ _ F E fa eb (slots h136) (L h136) (R h136) (fun _=>rfl) (fun _=>rfl)
    (left136 i) (right136 i) (across136 i)

#print axioms glue910
#print axioms glueShared
#print axioms glue118
#print axioms glue136
end CubicAttachment.NineteenBridge
