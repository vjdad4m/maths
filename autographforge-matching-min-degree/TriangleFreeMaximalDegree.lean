import MaximalMatchingPSD
import AutoGraphForge373
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace MaximumMatchingAugment.TriangleFreeMaximalDegree
open Finset SimpleGraph MatchingTotal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

def TriangleFree : Prop := ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c

private theorem matching_neighbor_cap {M : Family V} (m : MaxMatching (edges G) M)
    (tri : TriangleFree G) {a : V} (unmatched : a∉used M) : G.degree a≤M.card := by
  classical
  have membership (b : G.neighborFinset a) : ∃ p∈M,b.val∈p := by
    have e : ({a,b.val}:Finset V)∈edges G :=
      (edge_iff' G _).mpr ⟨a,b.val,(G.mem_neighborFinset _ _).mp b.2,rfl⟩
    obtain ⟨p,hp,hn⟩ := m.2.2 _ e
    obtain ⟨v,hv,hp'⟩ := not_disjoint_iff.mp hn
    rcases (show v=a ∨ v=b.val by simpa using hv) with rfl|rfl
    · exact (unmatched (mem_used.mpr ⟨p,hp,hp'⟩)).elim
    · exact ⟨p,hp,hp'⟩
  choose p pm pp using membership
  let f (b : G.neighborFinset a) : M := ⟨p b,pm b⟩
  have inj : Function.Injective f := by
    intro b c eq
    by_contra ne
    have bc : b.val≠c.val := fun e=>ne (Subtype.ext e)
    have h : p b=p c := congrArg Subtype.val eq
    obtain ⟨x,y,xy,edge⟩ := (edge_iff' G _).mp (m.1 (pm b))
    have bx := pp b
    have cy := pp c
    rw [←h,edge] at cy
    rw [edge] at bx
    have e : G.Adj b.val c.val := by
      rcases (show b.val=x ∨ b.val=y by simpa using bx) with bx|bx <;>
      rcases (show c.val=x ∨ c.val=y by simpa using cy) with cy|cy
      · exact (bc (bx.trans cy.symm)).elim
      · exact bx.symm ▸ cy.symm ▸ xy
      · exact bx.symm ▸ cy.symm ▸ xy.symm
      · exact (bc (bx.trans cy.symm)).elim
    exact tri a b.val c.val ((G.mem_neighborFinset _ _).mp b.2)
      ((G.mem_neighborFinset _ _).mp c.2) e
  have h := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_coe,card_neighborFinset_eq_degree] using h

theorem degree_le_maximal {M : Family V} (m : MaxMatching (edges G) M)
    (tri : TriangleFree G) : G.minDegree≤M.card := by
  classical
  by_cases hu : ∃ a,a∉used M
  · obtain ⟨a,ha⟩ := hu
    exact (G.minDegree_le_degree a).trans (matching_neighbor_cap G m tri ha)
  have covers : used M=univ := eq_univ_of_forall (fun v=>by
    by_contra h
    exact hu ⟨v,h⟩)
  have used_ct := MaximalMatchingPSD.maximum_used_card G m.1 m.2.1
  rw [covers,card_univ] at used_ct
  by_cases e : ∃ a b,G.Adj a b
  · obtain ⟨a,b,ab⟩ := e
    have dis : Disjoint (G.neighborFinset a) (G.neighborFinset b) := disjoint_left.mpr
      (fun z za zb => tri a b z ab ((G.mem_neighborFinset _ _).mp za)
        ((G.mem_neighborFinset _ _).mp zb))
    have h := card_le_univ (G.neighborFinset a ∪ G.neighborFinset b)
    rw [card_union_of_disjoint dis,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at h
    have h1 := G.minDegree_le_degree a
    have h2 := G.minDegree_le_degree b
    omega
  · cases isEmpty_or_nonempty V with
    | inl h =>
      simp [SimpleGraph.minDegree]
    | inr h =>
      obtain ⟨v⟩ := h
      have u : G.neighborFinset v=∅ := eq_empty_iff_forall_notMem.mpr
        (fun w h=>e ⟨v,w,(G.mem_neighborFinset _ _).mp h⟩)
      have cap := G.minDegree_le_degree v
      rw [←card_neighborFinset_eq_degree,u,card_empty] at cap
      exact cap.trans (Nat.zero_le _)

theorem row5194 {M : Family V} (m : MaxMatching (edges G) M)
    (bad : M.card<G.minDegree) : ¬TriangleFree G :=
  fun tri=>not_lt_of_ge (degree_le_maximal G m tri) bad

theorem bipartite_triangle_free (hi : G.IsBipartite) : TriangleFree G := by
  obtain ⟨col⟩ := hi
  intro a b c ab ac bc
  have x : (col a).val≠(col b).val := fun e=>col.valid ab (Fin.ext e)
  have y : (col a).val≠(col c).val := fun e=>col.valid ac (Fin.ext e)
  have z : (col b).val≠(col c).val := fun e=>col.valid bc (Fin.ext e)
  have i := (col a).isLt
  have j := (col b).isLt
  have k := (col c).isLt
  omega

theorem row5193 {M : Family V} (m : MaxMatching (edges G) M)
    (bad : M.card<G.minDegree) : ¬G.IsBipartite :=
  fun hi=>row5194 G m bad (bipartite_triangle_free G hi)

theorem maximal_pos {M : Family V} (m : MaxMatching (edges G) M)
    {a b : V} (ab : G.Adj a b) : 0<M.card := by
  have p : ({a,b}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨a,b,ab,rfl⟩
  obtain ⟨e,he,_⟩ := m.2.2 _ p
  exact card_pos.mpr ⟨e,he⟩

theorem row5195 [Nontrivial V] {M : Family V} (m : MaxMatching (edges G) M)
    (bad : M.card<AutoGraphForge373.psd G) : ¬G.IsTree := by
  intro t
  obtain ⟨x⟩ := t.connected.nonempty
  obtain ⟨y,ne⟩ := exists_ne x
  obtain ⟨z,e⟩ := (t.connected x y).nonempty_neighborSet_left ne.symm
  have h := maximal_pos G m e
  rw [AutoGraphForge373.tree_psd_one G t] at bad
  omega

#print axioms degree_le_maximal
#print axioms row5193
#print axioms row5194
#print axioms row5195
end MaximumMatchingAugment.TriangleFreeMaximalDegree
