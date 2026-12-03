import MatchingClawEdgeCover
import Mathlib.Tactic.NormNum

namespace MaximumMatchingAugment.TriangleEdgeCoverGap
open SimpleGraph Finset MatchingTotal

abbrev V := Fin 6 × Fin 3

def E (a b : V) : Prop := a.1=b.1 ∧ a.2≠b.2
instance (a b : V) : Decidable (E a b) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h=>h.2 rfl⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

theorem claw : ClawFreeTree.ClawFree graph := by
  intro v a b c va vb vc ab ac bc
  exact Or.inl ⟨va.1.symm.trans vb.1,fun e=>ab (Prod.ext (va.1.symm.trans vb.1) e)⟩

def fiber (i : Fin 6) : Finset V := univ.filter fun v=>v.1=i
theorem fiber_card : ∀ i,(fiber i).card=3 := by decide

private theorem home {p : Finset V} (hp : p∈edges graph) : ∃ i,p⊆fiber i := by
  obtain ⟨a,b,e,rfl⟩ := (edge_iff' graph _).mp hp
  refine ⟨a.1,?_⟩
  intro x hx
  rcases (show x=a ∨ x=b by simpa using hx) with rfl|rfl
  · simp [fiber]
  · exact mem_filter.mpr ⟨mem_univ _,e.1.symm⟩

private theorem pair_card' {p : Finset V} (hp : p∈edges graph) : p.card=2 := by
  obtain ⟨a,b,e,rfl⟩ := (edge_iff' graph _).mp hp
  exact card_pair e.ne

theorem matching_upper {M : Family V} (m : IsMaximum graph M) : M.card≤6 := by
  classical
  have h (p : M) : ∃ i,p.val⊆fiber i := home (m.1 p.2)
  choose f hf using h
  have inj : Function.Injective f := by
    intro p q eq
    by_contra ne
    have pq : p.val≠q.val := fun e=>ne (Subtype.ext e)
    have dis := m.2.1 _ p.2 _ q.2 pq
    have cap := card_le_card (union_subset (hf p) (eq.symm ▸ hf q))
    rw [card_union_of_disjoint dis,pair_card' (m.1 p.2),pair_card' (m.1 q.2),fiber_card] at cap
    omega
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem cover_lower {F : Family V} (f : IsEdgeCover graph F) : 12≤F.card := by
  classical
  let B (i : Fin 6) := F.filter fun p=>p⊆fiber i
  have two (i : Fin 6) : 2≤(B i).card := by
    have c : fiber i⊆used (B i) := by
      intro x hx
      have xi : x.1=i := (mem_filter.mp hx).2
      have xu : x∈used F := f.2 ▸ mem_univ x
      obtain ⟨p,hp,xp⟩ := mem_used.mp xu
      obtain ⟨j,hj⟩ := home (f.1 hp)
      have xj : x.1=j := (mem_filter.mp (hj xp)).2
      have ij : j=i := xj.symm.trans xi
      exact mem_used.mpr ⟨p,mem_filter.mpr ⟨hp,ij ▸ hj⟩,xp⟩
    have low := card_le_card c
    rw [fiber_card] at low
    have ub : (used (B i)).card ≤ 2*(B i).card := by
      calc
        _ ≤ ∑ p∈B i,p.card := card_biUnion_le
        _ = ∑ _p∈B i,2 := sum_congr rfl fun p hp=>pair_card' (f.1 (mem_filter.mp hp).1)
        _ = _ := by simp [Nat.mul_comm]
    omega
  have dis (i j : Fin 6) (ne : i≠j) : Disjoint (B i) (B j) := by
    rw [Finset.disjoint_left]
    intro p pi pj
    have e := f.1 (mem_filter.mp pi).1
    have ne' : p.Nonempty := card_pos.mp (by rw [pair_card' e]; decide)
    obtain ⟨x,hx⟩ := ne'
    have i' := (mem_filter.mp ((mem_filter.mp pi).2 hx)).2
    have j' := (mem_filter.mp ((mem_filter.mp pj).2 hx)).2
    exact ne (i'.symm.trans j')
  have sub : (univ : Finset (Fin 6)).biUnion B⊆F := by
    intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp h).1
  have cap := card_le_card sub
  rw [card_biUnion (fun i _ j _ ne=>dis i j ne)] at cap
  have low : (∑ _i : Fin 6,2)≤∑ i : Fin 6,(B i).card := sum_le_sum fun i _=>two i
  norm_num at low
  exact low.trans cap

private theorem no_iso : ∀ x : V, ∃ y,graph.Adj x y := by decide

/-- Six disjoint triangles refute the unrestricted reading of row 5053. -/
theorem row5053_disconnected :
    ∃ M F : Family V, IsMaximum graph M ∧ IsEdgeCover graph F ∧
      (∀ E, IsEdgeCover graph E → F.card≤E.card) ∧
      7*M.card+5<4*F.card ∧ ClawFreeTree.ClawFree graph := by
  classical
  obtain ⟨M,m⟩ := exists_maximum graph
  obtain ⟨F,f,_⟩ := edge_cover_from_maximum graph m no_iso
  let L := (edges graph).powerset.filter (IsEdgeCover graph)
  have he : L.Nonempty := ⟨F,mem_filter.mpr ⟨mem_powerset.mpr f.1,f⟩⟩
  obtain ⟨F,hF,min⟩ := exists_min_image L Finset.card he
  have cov := (mem_filter.mp hF).2
  have l := cover_lower cov
  have u := matching_upper m
  exact ⟨M,F,m,cov,fun E e=>min E (mem_filter.mpr ⟨mem_powerset.mpr e.1,e⟩),by omega,claw⟩

#print axioms row5053_disconnected
end MaximumMatchingAugment.TriangleEdgeCoverGap
