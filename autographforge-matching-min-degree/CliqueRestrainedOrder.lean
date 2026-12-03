import RestrainedOrderBasis
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace MaximumMatchingAugment.CliqueRestrainedOrder
open SimpleGraph Finset
open NonplanarRestrainedOrder (Restrained number)

abbrev V := Fin 13
def Rel (a b : V) : Prop :=
  a≠b ∧ ((a.val<4 ∧ b.val<4) ∨ (a=0 ∧ 4≤b.val) ∨ (b=0 ∧ 4≤a.val))
instance (a b : V) : Decidable (Rel a b) := by unfold Rel; infer_instance

def graph : SimpleGraph V where
  Adj := Rel
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel Rel)

theorem clique : ¬graph.CliqueFree 4 := fun h=>h _ (by decide : graph.IsNClique 4 ({0,1,2,3}:Finset V))
private theorem reaches_center : ∀ a : V,a=0 ∨ graph.Adj a 0 := by decide
theorem connected : graph.Connected := by
  have p (a : V) : graph.Reachable a 0 := by
    rcases reaches_center a with rfl|e
    · exact .rfl
    · exact e.reachable
  exact ⟨fun a b=>(p a).trans (p b).symm⟩

private def L : Finset V := univ.filter (fun v=>4≤v.val)
private theorem leaf : ∀ a : V,a∈L → ∀ b,graph.Adj a b ↔ b=0 := by decide
private theorem lcard : L.card=9 := by decide
private theorem leaves_mem {S : Finset V} (d : Restrained graph S) : L⊆S := by
  intro a al
  by_contra no
  obtain ⟨⟨b,bs,ab⟩,⟨c,cs,ac⟩⟩ := d a no
  have x := (leaf a al b).mp ab
  have y := (leaf a al c).mp ac
  exact cs ((y.trans x.symm) ▸ bs)

theorem exact_restrained : number graph=10 := by
  let Q : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ Restrained graph S}
  have ok : Restrained graph (insert 0 L) := by unfold Restrained; decide
  have cd : (insert (0:V) L).card=10 := by decide
  have z : 10∈Q := ⟨_,cd,ok⟩
  apply le_antisymm (Nat.sInf_le z)
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem (s:=Q) ⟨10,z⟩
  have max := card_le_card (leaves_mem h)
  rw [lcard] at max
  by_contra! less
  have eq : L=S := eq_of_subset_of_card_le (leaves_mem h) (by rw [lcard]; omega)
  rw [←eq] at h
  exact (by unfold Restrained; decide : ¬Restrained graph L) h

theorem rows5312_5313_counterexample :
    graph.Connected ∧ ¬graph.CliqueFree 4 ∧
      15*Fintype.card V+52≤28*number graph := by
  exact ⟨connected,clique,by rw [exact_restrained]; decide⟩

#print axioms exact_restrained
#print axioms rows5312_5313_counterexample
end MaximumMatchingAugment.CliqueRestrainedOrder
