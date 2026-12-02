import BridgeShoreRoot

/-! A two-exit shore with distinct exit vertices has exactly two degree-two
vertices, and its rooted order can be chosen when the model swaps its ports. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option maxHeartbeats 6000000

theorem distinct_ports_profile {A : Finset V} (S : Split G A) (cub : ∀ x,G.degree x=3)
    (diff : S.b≠S.outer) (x : (A\S.B : Finset V)) :
    (G.induce ((A\S.B : Finset V) : Set V)).degree x =
      if x.val=S.b ∨ x.val=S.outer then 2 else 3 := by
  let C := A\S.B
  have B : S.a∈boundary G C S.b := mem_sdiff.mpr
    ⟨(G.mem_neighborFinset _ _).mpr S.bridgeAdj.symm,fun h=>(mem_sdiff.mp h).2 S.aB⟩
  have P : S.exterior∈boundary G C S.outer := mem_sdiff.mpr
    ⟨(G.mem_neighborFinset _ _).mpr S.exteriorAdj,fun h=>S.exteriorOut (mem_sdiff.mp h).1⟩
  have outs (y : V) (hy : y∈boundary G C x.val) :
      (x.val=S.b ∧ y=S.a) ∨ (x.val=S.outer ∧ y=S.exterior) := by
    obtain ⟨N,O⟩ := mem_sdiff.mp hy
    have e := (G.mem_neighborFinset _ _).mp N
    obtain ⟨xA,xB⟩ := mem_sdiff.mp x.prop
    by_cases h : y∈A
    · have yB : y∈S.B := by by_contra yB; exact O (mem_sdiff.mpr ⟨h,yB⟩)
      have t := S.onlyBridge y yB x.val xB e.symm
      exact Or.inl ⟨t.2,t.1⟩
    · exact Or.inr (S.onlyExterior x.val xA y h e)
  have account := (SixTwoExit.boundary_add_induced_degree G C x).trans (cub x.val)
  change (boundary G C x.val).card + (G.induce ((A\S.B : Finset V) : Set V)).degree x = 3 at account
  by_cases b : x.val=S.b
  · have eq : boundary G C x.val={S.a} := by
      ext y
      rw [mem_singleton]
      exact ⟨fun yb => (outs y yb).elim And.right
        (fun p=>False.elim (diff (b.symm.trans p.1))),fun yb=>yb.symm ▸ (b.symm ▸ B)⟩
    rw [eq,card_singleton] at account
    simpa [b] using (show (G.induce ((A\S.B : Finset V) : Set V)).degree x=2 by omega)
  · by_cases p : x.val=S.outer
    · have eq : boundary G C x.val={S.exterior} := by
        ext y
        rw [mem_singleton]
        exact ⟨fun yb => (outs y yb).elim (fun z=>False.elim (b z.1)) And.right,
          fun yb=>yb.symm ▸ (p.symm ▸ P)⟩
      rw [eq,card_singleton] at account
      simpa [b,p] using (show (G.induce ((A\S.B : Finset V) : Set V)).degree x=2 by omega)
    · have eq : boundary G C x.val=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun y hy => (outs y hy).elim (fun e=>b e.1) (fun e=>p e.1)
      rw [eq,card_empty] at account
      simpa [b,p] using account

theorem rooted_distinct_ports {A : Finset V} (S : Split G A) (cub : ∀ x,G.degree x=3)
    (diff : S.b≠S.outer)
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (bridge exterior : W) (degrees : ∀ w,H.degree w=2 ↔ w=bridge ∨ w=exterior)
    (swap : H ≃g H) (swap_b : swap bridge=exterior) (swap_e : swap exterior=bridge)
    (F : G.induce ((A\S.B : Finset V) : Set V) ≃g H) :
    ∃ E : G.induce ((A\S.B : Finset V) : Set V) ≃g H,
        E ⟨S.b,S.bRest⟩=bridge ∧ E ⟨S.outer,S.portRest⟩=exterior := by
  let C := (A\S.B : Finset V)
  let b : C := ⟨S.b,S.bRest⟩
  let p : C := ⟨S.outer,S.portRest⟩
  have hb : (G.induce (C : Set V)).degree b=2 := by
    rw [distinct_ports_profile G S cub diff b]
    simp [b]
  have hp : (G.induce (C : Set V)).degree p=2 := by
    rw [distinct_ports_profile G S cub diff p]
    simp [p]
  have sep : F b≠F p := fun e=>diff (congrArg Subtype.val (F.injective e))
  have b2 := (degrees (F b)).mp ((F.degree_eq b).trans hb)
  have p2 := (degrees (F p)).mp ((F.degree_eq p).trans hp)
  rcases b2 with b2|b2
  · exact ⟨F,b2,p2.resolve_left (fun h=>sep (b2.trans h.symm))⟩
  · have pe := p2.resolve_right (fun h=>sep (b2.trans h.symm))
    exact ⟨F.trans swap, by change swap (F b)=bridge; rw [b2,swap_e],
      by change swap (F p)=exterior; rw [pe,swap_b]⟩

#print axioms distinct_ports_profile
#print axioms rooted_distinct_ports
end CubicAttachment.BridgeShore
