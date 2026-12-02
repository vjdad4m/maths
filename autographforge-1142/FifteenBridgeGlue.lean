import BridgeShoreRoot
import FifteenBridgeWitness

/-! A rooted isomorphism on each shore determines the whole bridge splice. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph

abbrev L := Fin Prisms.p1.size
abbrev R := SixTwoExit.V
abbrev W := FifteenBridge.V

private def leftSlot (x : L) : W := ⟨x.val+6,by
  have h := x.isLt
  change x.val<9 at h
  omega⟩

private def rightSlot : R→W := ![4,0,1,2,3,5]
private def slot : Sum L R→W := Sum.elim leftSlot rightSlot
private theorem slot_inj : Function.Injective slot := by decide
private theorem slot_surj : Function.Surjective slot := by decide
private noncomputable def slots : Sum L R ≃ W :=
  Equiv.ofBijective slot ⟨slot_inj,slot_surj⟩

private theorem left_edges : ∀ a b : L,
    FifteenBridge.G.Adj (leftSlot a) (leftSlot b)↔Prisms.p1.G.Adj a b := by decide
private theorem right_edges : ∀ a b : R,
    FifteenBridge.G.Adj (rightSlot a) (rightSlot b)↔(SixTwoExit.model 62).Adj a b := by decide
private theorem across_edges : ∀ (a : L) (b : R),
    FifteenBridge.G.Adj (leftSlot a) (rightSlot b)↔a=Prisms.p1.port∧b=4 := by decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option maxHeartbeats 6000000

theorem gluing_from_rooted_shores {A : Finset V} (S : Split G A)
    (F : G.induce (S.B : Set V) ≃g Prisms.p1.G)
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g SixTwoExit.model 62)
    (fa : F ⟨S.a,S.aB⟩=Prisms.p1.port) (eb : E ⟨S.b,S.bRest⟩=4) :
    Nonempty (G.induce (A : Set V) ≃g FifteenBridge.G) := by
  let B := (S.B : Set V)
  let C := ((A\S.B : Finset V) : Set V)
  let A' := (A : Set V)
  let a' : B := ⟨S.a,S.aB⟩
  let b' : C := ⟨S.b,S.bRest⟩
  let inclL (x : B) : A' := ⟨x.val,S.subset x.prop⟩
  let inclR (y : C) : A' := ⟨y.val,(mem_sdiff.mp y.prop).1⟩
  let incl : Sum B C→A' := Sum.elim inclL inclR
  have iL : ∀x : B,incl (.inl x)=inclL x := fun _=>rfl
  have iR : ∀x : C,incl (.inr x)=inclR x := fun _=>rfl
  have incl_inj : Function.Injective incl := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : A' => z.val) h))
    · have h' : x.val=y.val := congrArg (fun z : A' => z.val) h
      exact False.elim ((mem_sdiff.mp y.prop).2 (h' ▸ x.prop))
    · have h' : x.val=y.val := congrArg (fun z : A' => z.val) h
      exact False.elim ((mem_sdiff.mp x.prop).2 (h'.symm ▸ y.prop))
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : A' => z.val) h))
  have incl_surj : Function.Surjective incl := by
    intro x
    by_cases h : x.val∈S.B
    · exact ⟨.inl ⟨x.val,h⟩,Subtype.ext rfl⟩
    · exact ⟨.inr ⟨x.val,mem_sdiff.mpr ⟨x.prop,h⟩⟩,Subtype.ext rfl⟩
  let fromSum : Sum B C ≃ A' := Equiv.ofBijective incl ⟨incl_inj,incl_surj⟩
  let J : Sum B C ≃ Sum L R := Equiv.sumCongr F.toEquiv E.toEquiv
  let target : A' ≃ W := (fromSum.symm.trans J).trans slots
  have evalL (x : B) : target (incl (.inl x))=leftSlot (F x) := by
    change slots (J (fromSum.symm (fromSum (.inl x))))=_
    rw [fromSum.symm_apply_apply]
    rfl
  have evalR (y : C) : target (incl (.inr y))=rightSlot (E y) := by
    change slots (J (fromSum.symm (fromSum (.inr y))))=_
    rw [fromSum.symm_apply_apply]
    rfl
  let H := G.induce A'
  have cross (x : B) (y : C) :
      H.Adj (incl (.inl x)) (incl (.inr y))↔x=a'∧y=b' := by
    change G.Adj x.val y.val↔x=a'∧y=b'
    constructor
    · intro xy
      have K := S.onlyBridge x.val x.prop y.val (mem_sdiff.mp y.prop).2 xy
      exact ⟨Subtype.ext K.1,Subtype.ext K.2⟩
    · rintro ⟨rfl,rfl⟩
      exact S.bridgeAdj
  refine ⟨{toEquiv := target,map_rel_iff' := ?_}⟩
  intro x y
  obtain ⟨sx,rfl⟩ := incl_surj x
  obtain ⟨sy,rfl⟩ := incl_surj y
  rcases sx with x|x <;> rcases sy with y|y
  · rw [evalL,evalL,left_edges]
    exact F.map_rel_iff
  · rw [evalL,evalR,across_edges,cross,←fa,←eb]
    exact and_congr F.injective.eq_iff E.injective.eq_iff
  · rw [FifteenBridge.G.adj_comm,H.adj_comm,evalR,evalL,across_edges,cross,←fa,←eb]
    exact and_congr F.injective.eq_iff E.injective.eq_iff
  · rw [evalR,evalR,right_edges]
    exact E.map_rel_iff

#print axioms gluing_from_rooted_shores
end CubicAttachment.BridgeShore
