import EulerianCliqueMatching
import StarCographIso
import ChordalBasis

namespace MaximumMatchingAugment.CliqueSaturated
open SimpleGraph Finset MatchingTotal

open private no_two_attachments from EulerianCliqueMatching

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem no_extra {M : Family V} (m : IsMaximum G M) {C : Finset V}
    (c : G.IsClique (C:Set V)) (sz : C.card=2*M.card)
    {x y : V} (hx : x∉C) (hy : y∉C) (e : G.Adj x y) : False := by
  obtain ⟨N,hn,hm,hu,hc⟩ := match_even_clique G _ C sz c
  let p : Finset V := {x,y}
  have dj (q : Finset V) (hq : q∈N) : Disjoint p q := by
    refine Finset.disjoint_left.mpr fun z hz hqz => ?_
    have hC := hu ▸ mem_used.mpr ⟨q,hq,hqz⟩
    rcases (show z=x ∨ z=y by simpa [p] using hz) with rfl|rfl
    · exact hx hC
    · exact hy hC
  have pm : p∉N := fun h=>Finset.disjoint_left.mp (dj _ h)
    (by simp [p] : x∈p) (by simp [p] : x∈p)
  have pe : p∈edges G := (edge_iff' G _).mpr ⟨x,y,e,rfl⟩
  have bound := m.2.2 _ (insert_subset pe hn) (add_matching hm dj)
  rw [card_insert_of_notMem pm,hc] at bound
  omega

theorem extreme_clique_partition_full {M : Family V} (m : IsMaximum G M)
    (h : 2*M.card≤G.cliqueNum) :
    ∃ C : Finset V, G.IsClique (C:Set V) ∧ C.card=G.cliqueNum ∧
      (∀ ⦃x y⦄, x∉C → y∉C → ¬G.Adj x y) ∧
      (∀ ⦃a b x y⦄, a∈C → b∈C → a≠b → x∉C → y∉C → x≠y →
        G.Adj x a → G.Adj y b → False) ∧
      (Even C.card ∨ (∀ ⦃x b⦄,x∉C → b∈C → ¬G.Adj x b)) := by
  classical
  obtain ⟨C,c⟩ := G.exists_isNClique_cliqueNum
  have sz := c.card_eq
  have upper : C.card ≤ 2*M.card+1 := by
    by_contra! h
    obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show 2*(M.card+1)≤C.card by omega)
    obtain ⟨N,hn,hm,_,hnc⟩ := match_even_clique G _ B hb (c.isClique.subset hB)
    have mm := m.2.2 _ hn hm
    omega
  refine ⟨C,c.isClique,sz,?_,?_,?_⟩
  · intro x y hx hy e
    by_cases q : C.card=2*M.card
    · exact no_extra G m c.isClique q hx hy e
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<C.card by omega)
    have sub : C.erase z⊆C := erase_subset _ _
    have s : (C.erase z).card=2*M.card := by
      rw [card_erase_of_mem hz]
      omega
    exact no_extra G m (c.isClique.subset sub) s (fun h=>hx (sub h)) (fun h=>hy (sub h)) e
  · intro a b x y ha hb ab hx hy xy xa yb
    by_cases q : C.card=2*M.card
    · exact no_two_attachments G m c.isClique q ha hb ab hx hy xy xa yb
    have sub : C.erase a⊆C := erase_subset _ _
    have s : (C.erase a).card=2*M.card := by
      rw [card_erase_of_mem ha]
      omega
    exact no_extra G m (c.isClique.subset sub) s (fun h=>hx (sub h))
      (fun h=>ne_of_mem_erase h rfl) xa

  · by_cases q : C.card=2*M.card
    · exact Or.inl ⟨M.card,by omega⟩
    · refine Or.inr ?_
      intro x b hx hb e
      have sub : C.erase b⊆C := erase_subset _ _
      have s : (C.erase b).card=2*M.card := by
        rw [card_erase_of_mem hb]
        omega
      exact no_extra G m (c.isClique.subset sub) s (fun h=>hx (sub h))
        (fun h=>ne_of_mem_erase h rfl) e

theorem extreme_clique_partition {M : Family V} (m : IsMaximum G M)
    (h : 2*M.card≤G.cliqueNum) :
    ∃ C : Finset V, G.IsClique (C:Set V) ∧
      (∀ ⦃x y⦄, x∉C → y∉C → ¬G.Adj x y) ∧
      (∀ ⦃a b x y⦄, a∈C → b∈C → a≠b → x∉C → y∉C → x≠y →
        G.Adj x a → G.Adj y b → False) := by
  obtain ⟨C,c,_,i,t,_⟩ := extreme_clique_partition_full G m h
  exact ⟨C,c,i,t⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem p4free_of_partition {C : Finset V} (c : G.IsClique (C:Set V))
    (i : ∀ ⦃x y⦄, x∉C → y∉C → ¬G.Adj x y)
    (t : ∀ ⦃a b x y⦄, a∈C → b∈C → a≠b → x∉C → y∉C → x≠y →
      G.Adj x a → G.Adj y b → False) : StarCographIso.P4Free G := by
  rintro ⟨f,h⟩
  have e01 := (h 0 1).2 (by rw [pathGraph_adj]; decide)
  have e23 := (h 2 3).2 (by rw [pathGraph_adj]; decide)
  have n02 : ¬G.Adj (f 0) (f 2) := fun e=>(by rw [pathGraph_adj]; decide : ¬(pathGraph 4).Adj 0 2) ((h 0 2).1 e)
  have n03 : ¬G.Adj (f 0) (f 3) := fun e=>(by rw [pathGraph_adj]; decide : ¬(pathGraph 4).Adj 0 3) ((h 0 3).1 e)
  have n13 : ¬G.Adj (f 1) (f 3) := fun e=>(by rw [pathGraph_adj]; decide : ¬(pathGraph 4).Adj 1 3) ((h 1 3).1 e)
  have ne (a b : Fin 4) (q : a≠b) : f a≠f b := fun u=>q (f.injective u)
  have h0 : f 0∉C := fun a=>i
    (fun b=>n02 (c a b (ne 0 2 (by decide))))
    (fun b=>n03 (c a b (ne 0 3 (by decide)))) e23
  have h1 : f 1∈C := Classical.byContradiction fun b=>i h0 b e01
  have h3 : f 3∉C := fun b=>n13 (c h1 b (ne 1 3 (by decide)))
  have h2 : f 2∈C := Classical.byContradiction fun b=>i b h3 e23
  exact t h1 h2 (ne 1 2 (by decide)) h0 h3 (ne 0 3 (by decide)) e01 e23.symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem chordal_of_partition {C : Finset V} (c : G.IsClique (C:Set V))
    (ind : ∀ ⦃x y⦄, x∉C → y∉C → ¬G.Adj x y) : TriangleChain.Chordal G := by
  classical
  apply TriangleChain.chordal_of_elimination G (fun x => if x∈C then 0 else 1)
  intro x y z xy xz ne hy hz
  by_cases hx : x∈C
  · have hy' : y∈C := by by_contra q; simp [hx,q] at hy
    have hz' : z∈C := by by_contra q; simp [hx,q] at hz
    exact c hy' hz' ne
  · exact c (Classical.byContradiction fun q=>ind hx q xy)
      (Classical.byContradiction fun q=>ind hx q xz) ne

theorem row5101 {M : Family V} (m : IsMaximum G M) (h : 2*M.card≤G.cliqueNum) :
    TriangleChain.Chordal G ∧ StarCographIso.P4Free G := by
  obtain ⟨_,c,i,t⟩ := extreme_clique_partition G m h
  exact ⟨chordal_of_partition G c i,p4free_of_partition G c i t⟩

#print axioms row5101
end MaximumMatchingAugment.CliqueSaturated
