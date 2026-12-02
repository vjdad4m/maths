import BridgeShoreSplit

/-! Generic rooted gluing for a single bridge between two shores. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option maxHeartbeats 6000000

theorem generic_gluing {A : Finset V} (S : Split G A)
    {L R W : Type*} (leftGraph : SimpleGraph L) (rightGraph : SimpleGraph R)
    (targetGraph : SimpleGraph W) (pL : L) (pR : R)
    (F : G.induce (S.B : Set V) ≃g leftGraph)
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g rightGraph)
    (fa : F ⟨S.a,S.aB⟩=pL) (eb : E ⟨S.b,S.bRest⟩=pR)
    (slots : Sum L R ≃ W) (leftSlot : L→W) (rightSlot : R→W)
    (hsLeft : ∀ a,slots (.inl a)=leftSlot a)
    (hsRight : ∀ b,slots (.inr b)=rightSlot b)
    (left_edges : ∀ a b,targetGraph.Adj (leftSlot a) (leftSlot b)↔leftGraph.Adj a b)
    (right_edges : ∀ a b,targetGraph.Adj (rightSlot a) (rightSlot b)↔rightGraph.Adj a b)
    (across_edges : ∀ a b,targetGraph.Adj (leftSlot a) (rightSlot b)↔a=pL∧b=pR) :
    Nonempty (G.induce (A : Set V) ≃g targetGraph) := by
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
    exact hsLeft (F x)
  have evalR (y : C) : target (incl (.inr y))=rightSlot (E y) := by
    change slots (J (fromSum.symm (fromSum (.inr y))))=_
    rw [fromSum.symm_apply_apply]
    exact hsRight (E y)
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
  · rw [targetGraph.adj_comm,H.adj_comm,evalR,evalL,across_edges,cross,←fa,←eb]
    exact and_congr F.injective.eq_iff E.injective.eq_iff
  · rw [evalR,evalR,right_edges]
    exact E.map_rel_iff

#print axioms generic_gluing
end CubicAttachment.BridgeShore
