import CubicLocalCut

namespace CubicLocalCut
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem boundary_at_least (hG : ∀ x,G.degree x=3)
    {s : Finset V} {x : V} {L : Finset V}
    (h : ∀ y∈s,G.Adj x y → y∈L) :
    3≤(boundary G s x).card+L.card := by
  have B : (G.neighborFinset x)∩s⊆L := by
    intro y hy
    exact h y (mem_inter.mp hy).2 ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1)
  have D := card_sdiff_add_card_inter (G.neighborFinset x) s
  rw [card_neighborFinset_eq_degree,hG] at D
  have N := card_le_card B
  exact D ▸ Nat.add_le_add_left N _

theorem triple_boundary_five (hG : ∀x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {s : Finset V} (hs : s.card=3) : 5≤crossing G s := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hs
  have sum : crossing G ({a,b,c}:Finset V)=
      (boundary G {a,b,c} a).card+
      (boundary G {a,b,c} b).card+(boundary G {a,b,c} c).card := by
    rw [crossing, sum_insert (by simp [ab,ac]), sum_insert (by simp [bc]), sum_singleton]
    omega
  have A : 1≤(boundary G {a,b,c} a).card := by
    have H := boundary_at_least G hG (L:={b,c}) (x:=a) (s:={a,b,c}) (by
      intro y hy adj
      rcases mem_insert.mp hy with rfl|e
      · exact (G.loopless.irrefl _ adj).elim
      · exact e)
    rw [card_pair bc] at H
    omega
  have B : 1≤(boundary G {a,b,c} b).card := by
    have H := boundary_at_least G hG (L:={a,c}) (x:=b) (s:={a,b,c}) (by
      intro y hy adj
      rcases mem_insert.mp hy with rfl|e
      · exact mem_insert_self _ _
      · rcases mem_insert.mp e with rfl|e
        · exact (G.loopless.irrefl _ adj).elim
        · exact mem_insert_of_mem e)
    rw [card_pair ac] at H
    omega
  have C : 1≤(boundary G {a,b,c} c).card := by
    have H := boundary_at_least G hG (L:={a,b}) (x:=c) (s:={a,b,c}) (by
      intro y hy adj
      rcases mem_insert.mp hy with rfl|e
      · exact mem_insert_self _ _
      · rcases mem_insert.mp e with rfl|e
        · exact mem_insert_of_mem (mem_singleton_self _)
        · obtain rfl := mem_singleton.mp e
          exact (G.loopless.irrefl _ adj).elim)
    rw [card_pair ab] at H
    omega
  by_cases eab : G.Adj a b
  · by_cases eac : G.Adj a c
    · have ebc := tri _ _ _ eab eac
      have P := boundary_at_least G hG (L:={a}) (x:=b) (s:={a,b,c}) (by
        intro y hy adj
        rcases mem_insert.mp hy with rfl|e
        · exact mem_singleton_self _
        · rcases mem_insert.mp e with rfl|e
          · exact (G.loopless.irrefl _ adj).elim
          · obtain rfl := mem_singleton.mp e
            exact (ebc adj).elim)
      have Q := boundary_at_least G hG (L:={a}) (x:=c) (s:={a,b,c}) (by
        intro y hy adj
        rcases mem_insert.mp hy with rfl|e
        · exact mem_singleton_self _
        · rcases mem_insert.mp e with rfl|e
          · exact (ebc adj.symm).elim
          · obtain rfl := mem_singleton.mp e
            exact (G.loopless.irrefl _ adj).elim)
      rw [card_singleton] at P Q
      omega
    · have P := boundary_at_least G hG (L:={b}) (x:=a) (s:={a,b,c}) (by
        intro y hy adj
        rcases mem_insert.mp hy with rfl|e
        · exact (G.loopless.irrefl _ adj).elim
        · rcases mem_insert.mp e with rfl|e
          · exact mem_singleton_self _
          · obtain rfl := mem_singleton.mp e
            exact (eac adj).elim)
      have Q := boundary_at_least G hG (L:={b}) (x:=c) (s:={a,b,c}) (by
        intro y hy adj
        rcases mem_insert.mp hy with rfl|e
        · exact (eac adj.symm).elim
        · rcases mem_insert.mp e with rfl|e
          · exact mem_singleton_self _
          · obtain rfl := mem_singleton.mp e
            exact (G.loopless.irrefl _ adj).elim)
      rw [card_singleton] at P Q
      omega
  · have P := boundary_at_least G hG (L:={c}) (x:=a) (s:={a,b,c}) (by
      intro y hy adj
      rcases mem_insert.mp hy with rfl|e
      · exact (G.loopless.irrefl _ adj).elim
      · rcases mem_insert.mp e with rfl|e
        · exact (eab adj).elim
        · exact e)
    have Q := boundary_at_least G hG (L:={c}) (x:=b) (s:={a,b,c}) (by
      intro y hy adj
      rcases mem_insert.mp hy with rfl|e
      · exact (eab adj.symm).elim
      · rcases mem_insert.mp e with rfl|e
        · exact (G.loopless.irrefl _ adj).elim
        · exact e)
    rw [card_singleton] at P Q
    omega

#print axioms triple_boundary_five
end CubicLocalCut
