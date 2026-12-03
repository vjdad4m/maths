import CographSpectralOrder
import LapComponentRoots

open Finset Matrix Polynomial SimpleGraph
namespace CographSpectrum
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def p4Perm : Fin 4 → Fin 4 := ![2,0,3,1]
private def p4Emb : Fin 4 ↪ Fin 4 := ⟨p4Perm, by decide +kernel⟩

private theorem p4_complement_rule : ∀ i j : Fin 4,
    (p4Emb i≠p4Emb j ∧ ¬CographStructure1816.Consecutive (p4Emb i) (p4Emb j))
      ↔ CographStructure1816.Consecutive i j := by
  decide +kernel

theorem cograph_complement (h : IsCograph G) : CographResidue1816.Cograph Gᶜ := by
  rintro ⟨f,hf⟩
  apply h
  refine ⟨⟨fun i=>f (p4Emb i),f.injective.comp p4Emb.injective⟩,fun i j=>?_⟩
  change G.Adj (f (p4Emb i)) (f (p4Emb j)) ↔ _
  have rule := p4_complement_rule i j
  rw [←rule,←hf]
  constructor
  · intro a
    exact ⟨fun e=>a.ne (congrArg f e),fun b=>((G.compl_adj _ _).mp b).2 a⟩
  · intro ⟨e,non⟩
    by_contra miss
    exact non ((G.compl_adj _ _).mpr ⟨fun q=>e (f.injective q),miss⟩)

theorem cograph_induce (h : IsCograph G) (s : Set V) :
    CographResidue1816.Cograph (G.induce s) := by
  rintro ⟨f,hf⟩
  exact h ⟨⟨fun i=>(f i).val,Subtype.val_injective.comp f.injective⟩,fun i j=>hf i j⟩

theorem disconnected_component_order_lt (disc : ¬G.Connected) (C : G.ConnectedComponent) :
    @Fintype.card C.supp (Fintype.ofFinite _) < Fintype.card V := by
  classical
  let : Fintype C.supp := Fintype.ofFinite _
  apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : C.supp→V) Subtype.val_injective
  intro sur
  have all (v : V) : v∈C.supp := by obtain ⟨a,e⟩ := sur v; exact e ▸ a.property
  obtain ⟨x,hx⟩ := C.nonempty_supp
  apply disc
  have path (u v : V) : G.Reachable u v := by
    exact (SimpleGraph.ConnectedComponent.eq.mp ((all u).trans (all v).symm))
  let : Nonempty V := ⟨x⟩
  exact ⟨path⟩

#print axioms cograph_complement
end CographSpectrum
