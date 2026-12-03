import TreeCherryZeroForcing

namespace MaximumMatchingAugment.TreeCherryZeroForcing
open SimpleGraph Finset

-- Two-phase power domination, as in the repository PowerBasis module.
inductive Observed {V : Type*} (G : SimpleGraph V) (S : Finset V) : V → Prop where
  | root {v} (h : v ∈ S) : Observed G S v
  | neighbor {v w} (h : w ∈ S) (hvw : G.Adj v w) : Observed G S v
  | force {v w} (hvw : G.Adj v w) (hw : Observed G S w)
      (rest : ∀ u, G.Adj w u → u ≠ v → Observed G S u) : Observed G S v

noncomputable def power {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V, n = S.card ∧ ∀ v, Observed G S v}

def center (i : Fin 6) : V := ⟨4+i.val,by have := i.isLt; omega⟩
def cherry (i : Fin 6) : Finset V := {center i,left i,right i}

private theorem left_neighbor : ∀ i w,graph.Adj (left i) w ↔ w=center i := by decide
private theorem right_neighbor : ∀ i w,graph.Adj (right i) w ↔ w=center i := by decide
private theorem cherry_disjoint : ∀ i j,i≠j → Disjoint (cherry i) (cherry j) := by decide
private theorem sibling_ne : ∀ i,left i≠right i := by decide

private theorem missed_cherry {S : Finset V} (i : Fin 6) (avoid : Disjoint S (cherry i))
    {v : V} (o : Observed graph S v) : v∉twigs i := by
  induction o with
  | @root a ha =>
    exact fun hb=>disjoint_left.mp avoid ha (mem_insert_of_mem hb)
  | @neighbor a b hb ab =>
    intro hw
    rcases (show a=left i ∨ a=right i by simpa [twigs] using hw) with rfl|rfl
    · have eq := (left_neighbor _ _).mp ab
      exact disjoint_left.mp avoid hb (eq.symm ▸ (mem_insert_self _ _ : center i∈cherry i))
    · have eq := (right_neighbor _ _).mp ab
      exact disjoint_left.mp avoid hb (eq.symm ▸ (mem_insert_self _ _ : center i∈cherry i))
  | @force a b e ob all ihb ih =>
    intro h
    rcases (show a=left i ∨ a=right i by simpa [twigs] using h) with rfl|rfl
    · have eq := (left_neighbor _ _).mp e
      have eb := ((right_neighbor i b).mpr eq).symm
      exact ih (right i) eb (sibling_ne i).symm (by simp [twigs])
    · have eq := (right_neighbor _ _).mp e
      have eb := ((left_neighbor i b).mpr eq).symm
      exact ih (left i) eb (sibling_ne i) (by simp [twigs])

theorem power_lower : 6≤power graph := by
  classical
  have ex : {n | ∃ S : Finset V, n=S.card ∧ ∀ v,Observed graph S v}.Nonempty :=
    ⟨_,univ,rfl,fun _=>Observed.root (mem_univ _)⟩
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem ex
  have hit (i : Fin 6) : ∃ v∈S,v∈cherry i := by
    by_contra! h'
    have av : Disjoint S (cherry i) := disjoint_left.mpr h'
    have t := missed_cherry i av (h (left i))
    exact t (by simp [twigs])
  choose a seedMem ac using hit
  let f (i : Fin 6) : S := ⟨a i,seedMem i⟩
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have q : a i=a j := congrArg Subtype.val e
    exact disjoint_left.mp (cherry_disjoint i j ne) (ac i) (by rw [q]; exact ac j)
  have size := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_coe] at size
  unfold power
  rw [hs]
  exact size

def centers : Finset V := (univ : Finset (Fin 6)).image center

private theorem centers_dominate : ∀ v : V,v∈centers ∨ ∃ w∈centers,graph.Adj v w := by decide

theorem power_exact : power graph=6 := by
  apply le_antisymm _ power_lower
  have q : ∀ v,Observed graph centers v := by
    intro v
    rcases centers_dominate v with h|⟨w,hw,e⟩
    · exact .root h
    · exact .neighbor hw e
  have n : centers.card=6 := by decide
  exact Nat.sInf_le ⟨centers,n.symm,q⟩

theorem not_claw_free : ¬ClawFreeTree.ClawFree graph := by
  intro h
  have d := h 4 0 10 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (by decide : ¬(graph.Adj 0 10 ∨ graph.Adj 0 11 ∨ graph.Adj 10 11)) d

theorem rows5110_5112_counterexample :
    graph.IsTree ∧ graph.Connected ∧ ¬ClawFreeTree.ClawFree graph ∧
      3*graph.maxDegree<2*power graph+1 := by
  refine ⟨tree,tree.connected,not_claw_free,?_⟩
  rw [max_degree,power_exact]
  decide

#print axioms rows5110_5112_counterexample
end MaximumMatchingAugment.TreeCherryZeroForcing
