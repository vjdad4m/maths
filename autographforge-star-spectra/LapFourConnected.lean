import LapFourStructure
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph Matrix Polynomial Finset
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem closed_bipartite_iff_of_connected (con : G.Connected) :
    ClosedBipartiteTwoRegular G ↔
      (∀ i,G.degree i=2) ∧ ∃ c : V→Bool,∀ i j,G.Adj i j → c i≠c j := by
  constructor
  · rintro ⟨W,color,⟨u,hu⟩,deg,close⟩
    have all (w : V) : w∈W := by
      have r := (G.reachable_iff_reflTransGen u w).mp (con u w)
      induction r with
      | refl => exact hu
      | tail _ e ih => exact (close _ ih _ e).1
    exact ⟨fun i=>deg _ (all _),color,fun i j e=>(close _ (all _) _ e).2⟩
  · rintro ⟨deg,col,adj⟩
    obtain ⟨i⟩ := con.nonempty
    exact ⟨Set.univ,col,⟨i,Set.mem_univ _⟩,fun i _=>deg i,fun i _ j e=>⟨Set.mem_univ _,adj i j e⟩⟩

theorem tree_lap_lt_four_iff (tr : G.IsTree) :
    (∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) ↔ ∀ i,G.degree i≤2 := by
  rw [lap_lt_four_iff G]
  refine ⟨And.left,fun cap=>⟨cap,?_⟩⟩
  intro closed
  obtain ⟨all,_⟩ := (closed_bipartite_iff_of_connected G tr.connected).mp closed
  obtain ⟨i⟩ := tr.connected.nonempty
  have card : 1<Fintype.card V := by
    have z := G.degree_lt_card_verts i
    rw [all] at z
    omega
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp card
  obtain ⟨u,v,ne,du,dv⟩ := tr.exists_ne_and_degree_eq_one
  have two := all u
  omega

#print axioms closed_bipartite_iff_of_connected
#print axioms tree_lap_lt_four_iff
end LapComplement
