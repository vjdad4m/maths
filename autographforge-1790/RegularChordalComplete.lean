import ChordalElimination
import CographDistances

namespace RegularChordalComplete
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem complete_of_simplicial_regular (h : G.Connected)
    (reg : ∀ u v,G.degree u=G.degree v)
    (a : V) (simpA : ChordalElimination.SimplicialOn G univ a) :
    ∀ x y,x≠y → G.Adj x y := by
  let N (v : V) := insert v (G.neighborFinset v)
  have member (v u : V) : u∈N v ↔ u=v ∨ G.Adj v u := by
    simp [N,mem_insert,G.mem_neighborFinset]
  have size (v : V) : (N v).card=G.degree v+1 := by
    simp [N,card_insert_of_notMem,G.mem_neighborFinset]
  have clique (x y : V) (hx : x∈N a) (hy : y∈N a) (ne : x≠y) : G.Adj x y := by
    rcases (member a x).mp hx with xa|ax
    · subst x
      exact ((member a y).mp hy).resolve_left (Ne.symm ne)
    rcases (member a y).mp hy with ya|ay
    · subst y
      exact ax.symm
    exact simpA x (mem_univ _) y (mem_univ _) ne ax ay
  have same {u : V} (hu : u∈N a) : N u=N a := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro v hv
      apply (member u v).mpr
      by_cases eq : v=u
      · exact Or.inl eq
      · exact Or.inr (clique u v hu hv (Ne.symm eq))
    · rw [size,size,reg u a]
  have extend {u v : V} (p : G.Walk u v) : u∈N a → v∈N a := by
    induction p with
    | nil => exact id
    | cons e p ih =>
      intro hu
      apply ih
      rw [←same hu]
      exact (member _ _).mpr (Or.inr e)
  have full (v : V) : v∈N a := by
    obtain ⟨p⟩ := h a v
    exact extend p ((member _ _).mpr (Or.inl rfl))
  exact fun x y ne=>clique x y (full x) (full y) ne

theorem complete_of_chordal_regular (h : G.Connected)
    (reg : ∀ u v,G.degree u=G.degree v)
    (ch : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) :
    ∀ x y,x≠y → G.Adj x y := by
  obtain ⟨a⟩ := h.nonempty
  obtain ⟨v,_,sv⟩ := ChordalElimination.simplicial_exists ch (show (univ : Finset V).Nonempty from ⟨a,mem_univ _⟩)
  exact complete_of_simplicial_regular G h reg v sv

theorem normalized1790 (h : G.Connected)
    (reg : ∀ u v,G.degree u=G.degree v)
    (ch : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) : CographDistances.triameter G≤3 := by
  have full := complete_of_chordal_regular G h reg ch
  have bound (a b : V) : G.dist a b≤1 := by
    by_cases e : a=b
    · simp [e]
    · exact (dist_eq_one_iff_adj.mpr (full a b e)).le
  unfold CographDistances.triameter
  obtain ⟨x⟩ := h.nonempty
  apply csSup_le (s:={n | ∃ a b c,CographDistances.triScore G a b c=n}) ⟨_,x,x,x,rfl⟩
  rintro n ⟨a,b,c,rfl⟩
  unfold CographDistances.triScore
  have := bound a b
  have := bound b c
  have := bound a c
  omega

#print axioms normalized1790
end RegularChordalComplete
