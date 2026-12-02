import BridgeShoreSplit
import SixTwoExitRegion
import PortablePrisms

/-! The distinguished ports of the two minimal bridge shores. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option maxHeartbeats 6000000

theorem detached_port_degree_two {A : Finset V} (S : Split G A) (cub : ∀ x,G.degree x=3) :
    (G.induce (S.B : Set V)).degree ⟨S.a,S.aB⟩=2 := by
  have bN : S.b∉S.B := (mem_sdiff.mp S.bRest).2
  have C : boundary G S.B S.a={S.b} := by
    ext x
    rw [mem_singleton]
    constructor
    · intro h
      obtain ⟨xb,xo⟩ := mem_sdiff.mp h
      exact (S.onlyBridge _ S.aB _ xo ((G.mem_neighborFinset _ _).mp xb)).2
    · rintro rfl
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr S.bridgeAdj,bN⟩
  have I := SixTwoExit.boundary_add_induced_degree G S.B ⟨S.a,S.aB⟩
  rw [C,card_singleton,cub] at I
  omega

theorem detached_cube_iso_port {A : Finset V} (S : Split G A) (cub : ∀ x,G.degree x=3)
    (F : G.induce (S.B : Set V) ≃g Prisms.p1.G) :
    F ⟨S.a,S.aB⟩=Prisms.p1.port := by
  have E := F.degree_eq ⟨S.a,S.aB⟩
  rw [detached_port_degree_two G S cub,Prisms.p1.deg] at E
  by_contra no
  simp [no] at E

private theorem k33minus_degrees : ∀ v : SixTwoExit.V,
    (SixTwoExit.model 62).degree v=if v=1∨v=4 then 2 else 3 := by decide
private def swapSides : SixTwoExit.V→SixTwoExit.V := ![2,4,0,5,1,3]
private theorem swap_inj : Function.Injective swapSides := by decide
private theorem swap_edges : ∀ a b,
    (SixTwoExit.model 62).Adj (swapSides a) (swapSides b)↔(SixTwoExit.model 62).Adj a b := by decide
private noncomputable def swapIso : SixTwoExit.model 62 ≃g SixTwoExit.model 62 where
  toEquiv := Equiv.ofBijective swapSides ⟨swap_inj,Finite.surjective_of_injective swap_inj⟩
  map_rel_iff' := swap_edges _ _

theorem rooted_k33minus_iso {A : Finset V} (S : Split G A) (cub : ∀ x,G.degree x=3)
    (F : G.induce ((A\S.B : Finset V) : Set V) ≃g SixTwoExit.model 62) :
    ∃ E : G.induce ((A\S.B : Finset V) : Set V) ≃g SixTwoExit.model 62,
      E ⟨S.b,S.bRest⟩=4 ∧ E ⟨S.outer,S.portRest⟩=1 := by
  let C := A\S.B
  let I := G.induce (C : Set V)
  let b : (C : Set V) := ⟨S.b,S.bRest⟩
  let p : (C : Set V) := ⟨S.outer,S.portRest⟩
  have aOut : S.a∉C := fun h=>(mem_sdiff.mp h).2 S.aB
  have qOut : S.exterior∉C := fun h=>S.exteriorOut (mem_sdiff.mp h).1
  have eB : S.a∈boundary G C S.b :=
    mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr S.bridgeAdj.symm,aOut⟩
  have eP : S.exterior∈boundary G C S.outer :=
    mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr S.exteriorAdj,qOut⟩
  have min (x : (C : Set V)) : 2≤I.degree x := by
    rw [←F.degree_eq x,k33minus_degrees]
    split <;> decide
  have cut (x : (C : Set V)) : (boundary G C x.val).card+I.degree x=3 :=
    (SixTwoExit.boundary_add_induced_degree G C x).trans (cub x.val)
  have bd : I.degree b=2 := by
    have d := cut b
    have l := min b
    have z := card_pos.mpr ⟨S.a,eB⟩
    change (boundary G C S.b).card+I.degree b=3 at d
    omega
  have pd : I.degree p=2 := by
    have d := cut p
    have l := min p
    have z := card_pos.mpr ⟨S.exterior,eP⟩
    change (boundary G C S.outer).card+I.degree p=3 at d
    omega
  have ne : b≠p := by
    intro h
    have aq : S.a≠S.exterior := fun h=>S.exteriorOut (h ▸ S.subset S.aB)
    have bb : S.b=S.outer := congrArg Subtype.val h
    have both : ({S.a,S.exterior} : Finset V)⊆boundary G C S.b := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact eB
      · obtain rfl := mem_singleton.mp hz
        exact bb.symm ▸ eP
    have two := card_le_card both
    rw [card_pair aq] at two
    have account := cut b
    change (boundary G C S.b).card+I.degree b=3 at account
    omega
  have v2 (x : (C : Set V)) (degree2 : I.degree x=2) : F x=1∨F x=4 := by
    have z := F.degree_eq x
    rw [degree2,k33minus_degrees] at z
    by_contra! h
    simp [h] at z
  have fne : F b≠F p := fun h=>ne (F.injective h)
  rcases v2 b bd with b1|b4
  · have p4 : F p=4 := (v2 p pd).resolve_left (fun p1=>fne (b1.trans p1.symm))
    exact ⟨F.trans swapIso,by change swapSides (F b)=4; rw [b1]; rfl,
      by change swapSides (F p)=1; rw [p4]; rfl⟩
  · have p1 : F p=1 := (v2 p pd).resolve_right (fun p4=>fne (b4.trans p4.symm))
    exact ⟨F,b4,p1⟩

#print axioms detached_cube_iso_port
#print axioms rooted_k33minus_iso
end CubicAttachment.BridgeShore
