import TriameterParity
import MatchingOneCenter

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem sup_attained_of_pos {α : Type*} (S : Finset α) (f : α→ℕ)
    (pos : 0<S.sup f) : ∃ x∈S,f x=S.sup f := by
  have ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,Finset.sup_empty] at pos
    exact (Nat.not_lt_zero _) pos
  exact Finset.sup_mem_of_nonempty ne

theorem triameter_attained_of_pos (pos : 0<TriangleFreeTriameter.triameter G) :
    ∃ a b c : V, a≠b ∧ a≠c ∧ b≠c ∧
      G.dist a b+G.dist b c+G.dist a c=TriangleFreeTriameter.triameter G := by
  classical
  unfold TriangleFreeTriameter.triameter at pos ⊢
  let f (a b : V) := (((univ : Finset V).erase a).erase b).sup
    (fun c=>G.dist a b+G.dist b c+G.dist a c)
  let g (a : V) := ((univ : Finset V).erase a).sup (f a)
  change 0<(univ : Finset V).sup g at pos
  obtain ⟨a,_,ha⟩ := sup_attained_of_pos univ g pos
  have gpos : 0<g a := ha.symm ▸ pos
  obtain ⟨b,hb,hb'⟩ := sup_attained_of_pos (univ.erase a) (f a) gpos
  have fpos : 0<f a b := hb'.symm ▸ gpos
  obtain ⟨c,hc,hc'⟩ := sup_attained_of_pos ((univ.erase a).erase b) _ fpos
  exact ⟨a,b,c,Ne.symm (ne_of_mem_erase hb),
    Ne.symm (ne_of_mem_erase (mem_of_mem_erase hc)),Ne.symm (ne_of_mem_erase hc),
    hc'.trans (hb'.trans ha)⟩

private theorem reachable_triple_even (bip : G.IsBipartite) {x y z : V}
    (xy : G.Reachable x y) (yz : G.Reachable y z) :
    (G.dist x y+G.dist y z+G.dist x z)%2=0 := by
  obtain ⟨c,hc⟩ := bip
  have H (i j : V) (r : G.Reachable i j) : ((c i).val+G.dist i j)%2=(c j).val := by
    obtain ⟨p,hp⟩ := r.exists_walk_length_eq_dist
    rw [←hp]
    exact walk_parity G c (@hc) p
  have a := H x y xy
  have b := H y z yz
  have d := H x z (xy.trans yz)
  have cx := (c x).isLt
  have cy := (c y).isLt
  have cz := (c z).isLt
  omega

private theorem dist_lt_triameter {a b : V} (h : 1<G.dist a b) :
    G.dist a b<TriangleFreeTriameter.triameter G := by
  have ab : a≠b := by
    intro eq
    subst b
    simp at h
  have r : G.Reachable a b := by
    by_contra e
    simp only [G.dist_eq_zero_of_not_reachable e] at h
    omega
  obtain ⟨p⟩ := r
  cases p with
  | nil => exact (ab rfl).elim
  | @cons a c b ac q =>
    have cb : c≠b := by
      intro e
      subst c
      have u := dist_eq_one_iff_adj.mpr ac
      omega
    have d := ac.reachable.dist_triangle_left b
    have big := TriangleFreeTriameter.le_triameter G ac.ne ab cb
    omega

/-- Under Lean's finite-distance convention, disconnected bipartite
graphs can have odd triameter one, but never a larger odd triameter. -/
theorem odd_bipartite_triameter_le_one (bip : G.IsBipartite)
    (odd : TriangleFreeTriameter.triameter G%2=1) :
    TriangleFreeTriameter.triameter G=1 := by
  have pos : 0<TriangleFreeTriameter.triameter G := by omega
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := triameter_attained_of_pos G pos
  have no_lone {u v : V} (e : G.dist u v=TriangleFreeTriameter.triameter G) :
      TriangleFreeTriameter.triameter G=1 := by
    by_contra h
    have big : 1<G.dist u v := by omega
    have lt := dist_lt_triameter G big
    omega
  by_cases hab : G.Reachable a b
  · by_cases hbc : G.Reachable b c
    · have h := reachable_triple_even G bip hab hbc
      omega
    · have hac : ¬G.Reachable a c := fun r => hbc (hab.symm.trans r)
      simp only [G.dist_eq_zero_of_not_reachable hbc,G.dist_eq_zero_of_not_reachable hac,
        Nat.add_zero,Nat.add_zero] at eq
      exact no_lone eq
  · by_cases hac : G.Reachable a c
    · have hbc : ¬G.Reachable b c := fun r=>hab (hac.trans r.symm)
      simp only [G.dist_eq_zero_of_not_reachable hab,G.dist_eq_zero_of_not_reachable hbc,
        Nat.zero_add,Nat.zero_add] at eq
      exact no_lone eq
    · simp only [G.dist_eq_zero_of_not_reachable hab,G.dist_eq_zero_of_not_reachable hac,
        Nat.zero_add,Nat.add_zero] at eq
      exact no_lone eq

theorem row5086_unrestricted {M : Family V} (m : IsMaximum G M)
    (h : 2*M.card+1=TriangleFreeTriameter.triameter G) : ¬G.IsBipartite := by
  intro b
  have one := odd_bipartite_triameter_le_one G b (by omega)
  obtain ⟨x,y,z,_,_,_,eq⟩ := triameter_attained_of_pos G (by omega)
  rw [one] at eq
  have ex : G.dist x y=1 ∨ G.dist y z=1 ∨ G.dist x z=1 := by omega
  have cap : 1≤M.card := by
    rcases ex with e|e|e <;> exact one_le_of_edge G m (dist_eq_one_iff_adj.mp e)
  omega

#print axioms row5086_unrestricted
end MaximumMatchingAugment
