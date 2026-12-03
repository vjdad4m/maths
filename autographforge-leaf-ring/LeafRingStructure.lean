import LeafRingGraph
import Mathlib.Combinatorics.SimpleGraph.Clique

open Finset SimpleGraph
namespace LeafRing
set_option linter.unusedSimpArgs false

theorem reach_center_nat (n : ℕ) : graph.Reachable (center 0) (center (n:Core)) := by
  induction n with
  | zero => exact Reachable.rfl
  | succ n ih =>
    apply ih.trans
    have e : graph.Adj (center (n:Core)) (center ((n+1:ℕ):Core)) := by
      change ((n+1:ℕ):Core)=(n:Core)+1 ∨ (n:Core)=((n+1:ℕ):Core)+1
      exact Or.inl (by simp)
    exact e.reachable

theorem reach_center (i : Core) : graph.Reachable (center 0) (center i) := by
  simpa only [ZMod.natCast_zmod_val] using reach_center_nat i.val

theorem connected : graph.Connected := by
  have reach (v : Vertex) : graph.Reachable (center 0) v := by
    cases v with
    | inl i => exact reach_center i
    | inr p =>
      obtain ⟨i,j⟩ := p
      have e : graph.Adj (center i) (leaf i j) := rfl
      exact (reach_center i).trans e.reachable
  exact ⟨fun u v=>(reach u).symm.trans (reach v)⟩

def leaves : Finset Vertex := univ.map (⟨Sum.inr,Sum.inr_injective⟩ : Core×Fin 4 ↪ Vertex)

theorem leaves_card : leaves.card=160 := by
  simp [leaves,Fintype.card_prod]

theorem leaves_indep : graph.IsIndepSet (↑leaves : Set Vertex) := by
  intro u hu v hv _
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hv
  change ¬False
  exact not_false

#print axioms connected
end LeafRing
