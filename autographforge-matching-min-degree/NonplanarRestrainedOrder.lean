import SlaterNonplanarWitness
import RestrainedOrderBasis

namespace MaximumMatchingAugment.NonplanarRestrainedOrder
open SimpleGraph Finset
open SlaterNonplanarWitness (V graph connected parent no_independent_edge_drawing)

private def leaves : Finset V := univ.filter (fun v=>6≤v.val)
private theorem leaf_neighbor : ∀ v : V,v∈leaves → ∀ w,graph.Adj v w ↔ w=parent v := by decide
private theorem leafCount : leaves.card=18 := by decide

private theorem all_leaves_mem {D : Finset V} (d : Restrained graph D) : leaves⊆D := by
  intro v hv
  by_contra no
  obtain ⟨⟨x,hx,e⟩,⟨y,hy,f⟩⟩ := d v no
  have E := (leaf_neighbor v hv x).mp e
  have F := (leaf_neighbor v hv y).mp f
  rw [E] at hx
  rw [F] at hy
  exact hy hx

theorem restrained_exact : number graph=18 := by
  have seed : Restrained graph leaves := by unfold Restrained; decide
  apply le_antisymm (Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ Restrained graph D}) ⟨leaves,leafCount,seed⟩)
  let Q : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ Restrained graph D}
  obtain ⟨D,dc,ok⟩ := Nat.sInf_mem (s:=Q) ⟨18,leaves,leafCount,seed⟩
  have le := card_le_card (all_leaves_mem ok)
  rwa [leafCount,dc] at le

theorem row5270_witness : graph.Connected ∧
    ¬CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing graph ∧
      3*Fintype.card V<5*number graph := by
  exact ⟨connected,no_independent_edge_drawing,by rw [restrained_exact]; decide⟩

#print axioms restrained_exact
#print axioms row5270_witness
end MaximumMatchingAugment.NonplanarRestrainedOrder
