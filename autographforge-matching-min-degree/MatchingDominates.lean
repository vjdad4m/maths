import MaximumMatchingAugment
import SlaterResidue

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem pick_endpoint {M : Family V} (m : IsMaximum G M) (p : M) :
    ∃ w∈p.val, (∀ v∈p.val, v=w ∨ G.Adj v w) ∧
      ∀ x∉used M, (∃ z∈p.val,G.Adj x z) → G.Adj x w := by
  classical
  obtain ⟨a,b,ab,eq⟩ := (edge_iff' G _).mp (m.1 p.2)
  have e : ({a,b}:Finset V)∈M := eq ▸ p.2
  rw [eq]
  by_cases h : ∀ x∉used M, G.Adj x b → G.Adj x a
  · refine ⟨a,by simp,?_,?_⟩
    · intro v hv
      rcases (show v=a ∨ v=b by simpa using hv) with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr ab.symm
    · intro x hx ex
      obtain ⟨z,hz,xz⟩ := ex
      rcases (show z=a ∨ z=b by simpa using hz) with rfl|rfl
      · exact xz
      · exact h x hx xz
  · push Not at h
    obtain ⟨y,hy,yb,nya⟩ := h
    refine ⟨b,by simp,?_,?_⟩
    · intro v hv
      rcases (show v=a ∨ v=b by simpa using hv) with rfl|rfl
      · exact Or.inr ab
      · exact Or.inl rfl
    · intro x hx ex
      obtain ⟨z,hz,xz⟩ := ex
      rcases (show z=a ∨ z=b by simpa using hz) with rfl|rfl
      · have xy : x≠y := fun e => nya (e ▸ xz)
        exact (two_edge_augment_impossible G m hx hy xy e ab.ne xz yb).elim
      · exact xz

/-- Some choice of one endpoint of each maximum matching edge dominates
the graph, provided there are no isolated vertices. -/
theorem dominating_set_of_maximum {M : Family V} (m : IsMaximum G M)
    (no_iso : ∀ x,∃ y,G.Adj x y) :
    ∃ D : Finset V, MatchingTotal.Dominates G D ∧ D.card≤M.card := by
  classical
  choose w hw hcover hout using pick_endpoint G m
  let D := (univ : Finset M).image w
  have wD (p : M) : w p∈D := mem_image_of_mem w (mem_univ p)
  refine ⟨D,?_,?_⟩
  · intro x
    by_cases h : x∈used M
    · obtain ⟨p,hp,xp⟩ := mem_used.mp h
      rcases hcover ⟨p,hp⟩ x xp with e|e
      · exact Or.inl (e.symm ▸ wD ⟨p,hp⟩)
      · exact Or.inr ⟨_,wD ⟨p,hp⟩,e⟩
    · obtain ⟨y,xy⟩ := no_iso x
      have hy : y∈used M := by
        by_contra nf
        exact adj_unmatched_impossible G m h nf xy
      obtain ⟨p,hp,yp⟩ := mem_used.mp hy
      exact Or.inr ⟨_,wD ⟨p,hp⟩,hout ⟨p,hp⟩ x h ⟨y,yp,xy⟩⟩
  · calc D.card ≤ (univ : Finset M).card := card_image_le
      _ = M.card := by simp

theorem slater_le_size_of_dominating (D : Finset V) (dom : MatchingTotal.Dominates G D) :
    SlaterResidue.slaterNumber G≤D.card := by
  classical
  let N (v : V) := insert v (G.neighborFinset v)
  have sub : (univ : Finset V)⊆D.biUnion N := by
    intro x _
    rcases dom x with hx|⟨d,hd,h⟩
    · exact mem_biUnion.mpr ⟨x,hx,mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨d,hd,mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr h.symm)⟩
  have sw : SlaterResidue.SlaterWitness G D := by
    unfold SlaterResidue.SlaterWitness
    calc Fintype.card V ≤ (D.biUnion N).card := by simpa using card_le_card sub
      _ ≤ ∑ v∈D,(N v).card := card_biUnion_le
      _ = ∑ v∈D,(G.degree v+1) := by
        apply sum_congr rfl
        intro v _
        unfold N
        rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree]
  exact Nat.sInf_le (s:={n | ∃ S : Finset V, S.card=n ∧ SlaterResidue.SlaterWitness G S})
    ⟨D,rfl,sw⟩

theorem row5077 [Nontrivial V] {M : Family V} (m : IsMaximum G M)
    (bad : M.card<SlaterResidue.slaterNumber G) : ¬G.Connected := by
  intro conn
  have no_iso (x : V) : ∃ y,G.Adj x y := by
    obtain ⟨z,zx⟩ := exists_ne x
    exact (conn x z).nonempty_neighborSet_left zx.symm
  obtain ⟨D,dom,cap⟩ := dominating_set_of_maximum G m no_iso
  exact (Nat.not_lt_of_ge ((slater_le_size_of_dominating G D dom).trans cap)) bad

theorem row5078 [Nontrivial V] {M : Family V} (m : IsMaximum G M)
    (bad : M.card<SlaterResidue.slaterNumber G) : ¬G.IsTree :=
  fun tree => row5077 G m bad tree.connected

#print axioms row5077
#print axioms row5078
end MaximumMatchingAugment
