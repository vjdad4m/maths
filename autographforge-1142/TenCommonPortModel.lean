import BridgeCommonPortErase
import NinePortComplete
import BridgeShoreRoot

/-! The other ten-vertex two-exit shore: both exits are at the same vertex. -/
namespace CubicAttachment.TenCommonPort
open Finset SimpleGraph CubicLocalCut BridgeShore

abbrev W := Fin 10
private def masks : W→ℕ := ![280,292,74,133,161,82,164,88,515,256]
private def bit (a b : W) : Bool := (masks a).testBit b.val

def model : SimpleGraph W where
  Adj a b := bit a b=true
  symm := ⟨by have e : ∀ a b,bit a b=bit b a := by decide
              intro a b h; exact e a b ▸ h⟩
  loopless := ⟨by have e : ∀ a,bit a a=false := by decide
                  intro a h; rw [e a] at h; contradiction⟩
instance : DecidableRel model.Adj :=
  fun a b => inferInstanceAs (Decidable (bit a b=true))

private def embed9 (a : Fin Prisms.p1.size) : W := ⟨a.val,by have lt : a.val<9 := a.isLt; omega⟩

private theorem ordinary : ∀ a b : Fin Prisms.p1.size,
    model.Adj (embed9 a) (embed9 b) ↔ Prisms.p1.G.Adj a b := by decide

private theorem root_adj : ∀ a : Fin Prisms.p1.size,
    model.Adj (embed9 a) 9 ↔ a=Prisms.p1.port := by decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem common_rooted_iso {A : Finset V} (S : Split G A)
    (cub : ∀ x,G.degree x=3) (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    (sz : (A\S.B).card=10) (same : S.b=S.outer) :
    ∃ E : G.induce ((A\S.B : Finset V) : Set V) ≃g model,
        E ⟨S.b,S.bRest⟩=9 ∧ E ⟨S.outer,S.portRest⟩=9 := by
  obtain ⟨z, ds0, ex, hz, pz⟩ := common_port_erase G cub S same
  let C := A\S.B
  let D := C.erase S.outer
  let I := G.induce (C : Set V)
  let J := G.induce (D : Set V)
  let p : C := ⟨S.outer,S.portRest⟩
  have one : crossing G D=1 := by rw [←exit_count G D,ex,card_singleton]
  let z' : D := ⟨z,hz⟩
  have ds : D.card=9 := by change ((A\S.B).erase S.outer).card=9; rw [ds0,sz]
  obtain ⟨F⟩ := NinePort.nine_planar_cube J ((Fintype.card_coe D).trans ds)
    (one_edge_degree_profile G cub one) (fun a b c=>tri a.val b.val c.val)
    (NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (D : Set V)))
  have fz : F z'=Prisms.p1.port := by
    have d := F.degree_eq z'
    have N0 : (G.neighborFinset z \ D) = {S.outer} := by
      ext w
      rw [mem_singleton]
      constructor
      · intro wB
        have E : (z,w)∈exitPairs G D :=
          (mem_exitPairs G D z w).mpr ⟨hz,(mem_sdiff.mp wB).2,
            (G.mem_neighborFinset _ _).mp (mem_sdiff.mp wB).1⟩
        rw [ex,mem_singleton,Prod.mk.injEq] at E
        exact E.2
      · rintro rfl
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr pz.symm, notMem_erase _ _⟩
    have d0 := (SixTwoExit.boundary_add_induced_degree G D z').trans (cub z)
    change (G.neighborFinset z \ D).card + J.degree z'=3 at d0
    rw [N0,card_singleton] at d0
    have deg2 : J.degree z'=2 := by omega
    rw [deg2,Prisms.p1.deg] at d
    by_contra no
    simp [no] at d
  let inc (x : D) : C := ⟨x.val,(mem_erase.mp x.prop).2⟩
  have inc_inj : Function.Injective inc := fun a b h=>Subtype.ext (congrArg (fun z : C => z.val) h)
  have inc_ne (x : D) : inc x≠p := fun h=>(mem_erase.mp x.prop).1 (congrArg (fun z : C => z.val) h)
  let e (x : W) : C :=
    if h : x.val<9 then inc (F.symm ⟨x.val,h⟩) else p
  have e_low (x : Fin Prisms.p1.size) : e (embed9 x)=inc (F.symm x) := by
    have lt : x.val<9 := x.isLt
    simp [e,embed9,lt]
  have e_high : e 9=p := by simp [e]
  have ways (x : W) : (∃ y : Fin Prisms.p1.size, x=embed9 y) ∨ x=9 := by
    by_cases h : x.val<9
    · exact Or.inl ⟨⟨x.val,h⟩,Fin.ext rfl⟩
    · exact Or.inr (Fin.ext (by have lt := x.isLt; change x.val=9; omega))
  have ei : Function.Injective e := by
    intro a b h
    rcases ways a with A|A <;> rcases ways b with B|B
    · obtain ⟨x,rfl⟩ := A
      obtain ⟨y,rfl⟩ := B
      rw [e_low,e_low] at h
      rw [F.symm.injective (inc_inj h)]
    · obtain ⟨x,rfl⟩ := A
      subst b
      rw [e_low,e_high] at h
      exact False.elim (inc_ne _ h)
    · subst a
      obtain ⟨y,rfl⟩ := B
      rw [e_high,e_low] at h
      exact False.elim (inc_ne _ h.symm)
    · exact A.trans B.symm
  have es : Function.Surjective e := by
    intro x
    by_cases h : x.val=S.outer
    · exact ⟨9,e_high.trans (Subtype.ext h.symm)⟩
    · let u : D := ⟨x.val,mem_erase.mpr ⟨h,x.prop⟩⟩
      exact ⟨embed9 (F u),(e_low _).trans (by rw [F.symm_apply_apply])⟩
  have edge_p (x : D) : I.Adj (inc x) p ↔ x=z' := by
    constructor
    · intro adj
      have E : (x.val,p.val)∈exitPairs G D :=
        (mem_exitPairs G D _ _).mpr ⟨x.prop,notMem_erase _ _,adj⟩
      rw [ex,mem_singleton,Prod.mk.injEq] at E
      exact Subtype.ext E.1
    · rintro rfl
      exact pz.symm
  have rel (a b : W) : I.Adj (e a) (e b) ↔ model.Adj a b := by
    rcases ways a with A|A <;> rcases ways b with B|B
    · obtain ⟨x,rfl⟩ := A
      obtain ⟨y,rfl⟩ := B
      rw [e_low,e_low,ordinary]
      exact F.symm.map_rel_iff
    · obtain ⟨x,rfl⟩ := A
      subst b
      rw [e_low,e_high,edge_p,root_adj,←fz]
      exact (F.symm_apply_eq).trans Iff.rfl
    · subst a
      obtain ⟨y,rfl⟩ := B
      rw [e_high,e_low,I.adj_comm,edge_p,model.adj_comm,root_adj,←fz]
      exact (F.symm_apply_eq).trans Iff.rfl
    · rw [A,B,e_high]
      simp
  let J0 : model ≃g I := {
    toEquiv := Equiv.ofBijective e ⟨ei,es⟩
    map_rel_iff' := rel _ _ }
  have ho : J0.symm p=9 := by
    apply J0.injective
    rw [J0.apply_symm_apply]
    exact e_high.symm
  refine ⟨J0.symm, ?_, ho⟩
  simpa only [same] using ho

#print axioms common_rooted_iso
end CubicAttachment.TenCommonPort
