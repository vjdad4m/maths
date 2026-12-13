import TwoBranches

/-!
# A parity obstruction in a smallest counterexample

Take an independent set of branches and an equally large or smaller set
containing all their neighbors. Each neighbor meets at most three branches.
A parity argument leaves at most one exceptional branch in the projection.
-/
namespace Erdos64.Core
open SimpleGraph Finset
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {A B s : Finset V}

theorem even_difference (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (s t : Finset V)
    (he : (hits G v s % 2 = 0 ↔ hits G v t % 2 = 0)) : hits G v (symmDiff s t) % 2 = 0 := by
  let x := G.neighborFinset v ∩ s
  let y := G.neighborFinset v ∩ t
  have eq : G.neighborFinset v ∩ symmDiff s t = (x \ y) ∪ (y \ x) := by
    ext w
    simp only [mem_inter,mem_symmDiff,x,y,mem_union,mem_sdiff]
    tauto
  have dj : Disjoint (x \ y) (y \ x) :=
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
  rw [hits,eq,card_union_of_disjoint dj]
  change #x % 2 = 0 ↔ #y % 2 = 0 at he
  have hx := card_sdiff_add_card_inter x y
  have hy := card_sdiff_add_card_inter y x
  rw [inter_comm y x] at hy
  omega

/-- More variables than parity checks. -/
theorem parity_set (G : SimpleGraph V) [DecidableRel G.Adj] (lt : #B < #A) :
    ∃ s ⊆ A, s.Nonempty ∧ ∀ v ∈ B, hits G v s % 2 = 0 := by
  let f (t : Finset V) := B.filter (fun v => hits G v t % 2 = 0)
  have hc : #B.powerset < #A.powerset := by
    rw [card_powerset,card_powerset]
    exact Nat.pow_lt_pow_right (by decide) lt
  obtain ⟨u,hu,w,hw,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc (f := f)
    (fun _ _ => mem_powerset.mpr (filter_subset _ _))
  refine ⟨symmDiff u w,?_,nonempty_iff_ne_empty.mpr (mt symmDiff_eq_empty.mp ne),?_⟩
  · intro x hx
    exact (mem_symmDiff.mp hx).elim (fun h => mem_powerset.mp hu h.1)
      (fun h => mem_powerset.mp hw h.1)
  intro v hv
  have h : v ∈ f u ↔ v ∈ f w := by rw [eq]
  apply even_difference
  simpa [f,hv] using h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem power_inclusion {F : SimpleGraph V} (sub : F ≤ G) (pow : Power F) : Power G := by
  obtain ⟨k,x,p,hk,hp,hl⟩ := pow
  exact ⟨k,x,p.mapLe sub,hk,hp.mapLe sub,by simpa [Walk.mapLe] using hl⟩

/-- If all incidences into s are even and at most three, then any
branch with at least three neighbors outside s gives three projected edges. -/
theorem parity_obstruction (sm : Smaller V) (no : ¬ Power G) {a : V}
    (big : 1 < #s) (dis : Disjoint s B)
    (rows : ∀ v ∈ B, hits G v s % 2 = 0 ∧ hits G v s ≤ 3)
    (cols : ∀ x ∈ s, x ≠ a → 3 ≤ hits G x B) : False := by
  obtain ⟨x,hx,y,hy,ne,dx,dy⟩ := two_branches sm no big
  have contradiction (z : V) (hz : z ∈ s) (dz : #(mediators G s z) ≤ 2) : z = a := by
    by_contra n
    have sub : G.neighborFinset z ∩ B ⊆ mediators G s z := by
      intro v hv
      obtain ⟨e,vb⟩ := mem_inter.mp hv
      have pos : 0 < hits G v s := card_pos.mpr ⟨z,mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp e).symm,hz⟩⟩
      have := rows v vb
      exact mem_filter.mpr ⟨e,fun h => disjoint_left.mp dis h vb,by omega⟩
    have := (cols z hz n).trans (card_le_card sub)
    omega
  exact ne ((contradiction y hy dy).trans (contradiction x hx dx).symm)

/-- At the one unchecked row, drop one edge when the row is odd.
At most one branch loses a neighbor. -/
theorem one_row (sm : Smaller V) (no : ¬ Power G) {b : V} (hb : b ∈ B)
    (big : 1 < #s) (dis : Disjoint s B)
    (rows : ∀ v ∈ B, hits G v s ≤ 3)
    (ev : ∀ v ∈ B.erase b, hits G v s % 2 = 0)
    (cols : ∀ x ∈ s, 3 ≤ hits G x B) : False := by
  by_cases eb : hits G b s % 2 = 0
  · obtain ⟨a,_⟩ := card_pos.mp (by omega : 0 < #s)
    apply parity_obstruction (a := a) sm no big dis _ (fun x hx _ => cols x hx)
    intro v hv
    refine ⟨?_,rows v hv⟩
    by_cases ne : v = b
    · exact ne.symm ▸ eb
    exact ev v (mem_erase.mpr ⟨ne,hv⟩)
  have pos : 0 < hits G b s := by omega
  obtain ⟨a,ha⟩ := card_pos.mp pos
  have as' := (mem_inter.mp ha).2
  have ab : a ∉ B := disjoint_left.mp dis as'
  have bs : b ∉ s := fun bs => disjoint_left.mp dis bs hb
  classical
  let F := G.deleteEdges {s(b,a)}
  have free : ¬ Power F := fun h => no (power_inclusion (G.deleteEdges_le _) h)
  apply parity_obstruction (a := a) sm free big dis
  · intro v hv
    by_cases vb : v = b
    · subst v
      have eq : F.neighborFinset b ∩ s = (G.neighborFinset b ∩ s).erase a := by
        ext z
        have ne : b ≠ a := fun eq => ab (eq ▸ hb)
        simp [F,deleteEdges_adj,Sym2.eq_iff,ne,and_assoc,and_left_comm,and_comm]
      rw [hits,eq,card_erase_of_mem ha]
      have hi := rows b hb
      unfold hits at hi eb
      omega
    have va : v ≠ a := fun eq => ab (eq ▸ hv)
    have eq : F.neighborFinset v = G.neighborFinset v := by
      ext z
      simp [F,deleteEdges_adj,Sym2.eq_iff,vb,va]
    rw [hits,eq]
    exact ⟨ev v (mem_erase.mpr ⟨vb,hv⟩),rows v hv⟩
  intro x hx ne
  have xb : x ≠ b := fun eq => bs (eq ▸ hx)
  have eq : F.neighborFinset x = G.neighborFinset x := by
    ext z
    simp [F,deleteEdges_adj,Sym2.eq_iff,xb,ne]
  rw [hits,eq]
  exact cols x hx

theorem parity_power (sm : Smaller V) (hn : A.Nonempty) (size : #B ≤ #A)
    (dis : Disjoint A B) (rows : ∀ v ∈ B, hits G v A ≤ 3)
    (cols : ∀ x ∈ A, 3 ≤ hits G x B) : Power G := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨b,hb'⟩ := card_pos.mp (show 0 < hits G u B from lt_of_lt_of_le (by decide) (cols u hu))
  have hb := (mem_inter.mp hb').2
  have lt : #(B.erase b) < #A := by
    rw [card_erase_of_mem hb]
    have := card_pos.mpr (show B.Nonempty from ⟨b,hb⟩)
    omega
  obtain ⟨s,sub,⟨a,ha⟩,ev⟩ := parity_set G lt
  have big : 1 < #s := by
    obtain ⟨v,hv,ne⟩ := exists_mem_ne (show 1 < hits G a B from
      lt_of_lt_of_le (by decide) (cols a (sub ha))) b
    obtain ⟨e,vb⟩ := mem_inter.mp hv
    have pos : 0 < hits G v s := card_pos.mpr ⟨a,mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp e).symm,ha⟩⟩
    have := ev v (mem_erase.mpr ⟨ne,vb⟩)
    have le : hits G v s ≤ #s := card_le_card inter_subset_right
    omega
  by_contra no
  exact one_row sm no hb big (disjoint_left.mpr (fun _ hx => disjoint_left.mp dis (sub hx)))
    (fun v hv => (hit_mono G v sub).trans (rows v hv)) ev (fun x hx => cols x (sub hx))

/-- The minimality premise ranges over all graphs, including nonbipartite
ones. No search through finite orders enters this result. -/
theorem cubic_bipartite [Nonempty V] (sm : Smaller V) (reg : G.IsRegularOfDegree 3)
    (dis : Disjoint A B)
    (bp : ∀ ⦃x y⦄, G.Adj x y → x ∈ A ∧ y ∈ B ∨ x ∈ B ∧ y ∈ A) : Power G := by
  have d (x : V) : G.degree x = 3 := reg x
  have left (x) (hx : x ∈ A) : hits G x B = 3 := by
    have sub : G.neighborFinset x ⊆ B := by
      intro y hy
      exact ((bp ((G.mem_neighborFinset _ _).mp hy)).resolve_right
        (fun he => disjoint_left.mp dis hx he.1)).2
    rw [hits,inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree,d]
  have right (y) (hy : y ∈ B) : hits G y A = 3 := by
    have sub : G.neighborFinset y ⊆ A := by
      intro x hx
      exact ((bp ((G.mem_neighborFinset _ _).mp hx)).resolve_left
        (fun he => disjoint_left.mp dis he.1 hy)).2
    rw [hits,inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree,d]
  have size : #B ≤ #A := by
    have eq := flip_sum G A B
    rw [sum_congr rfl left,sum_congr rfl right] at eq
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id] at eq
    omega
  have hn : A.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty V›
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(G.neighborFinset x) by
      rw [G.card_neighborFinset_eq_degree,d]; decide)
    rcases bp ((G.mem_neighborFinset _ _).mp hy) with h | h
    · exact ⟨x,h.1⟩
    · exact ⟨y,h.2⟩
  exact parity_power sm hn size dis (fun y hy => (right y hy).le) (fun x hx => (left x hx).ge)

end
end Erdos64.Core

#print axioms Erdos64.Core.parity_set
#print axioms Erdos64.Core.parity_power
#print axioms Erdos64.Core.cubic_bipartite
