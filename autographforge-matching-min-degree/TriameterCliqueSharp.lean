import TriameterCliqueBound

namespace MaximumMatchingAugment.TriameterCliqueSharp
open SimpleGraph Finset MatchingTotal
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

abbrev V := Fin 6

def E (a b : V) : Prop := a≠b ∧ (a=0 ∨ b=0 ∨ (a.val<4 ∧ b.val<4))
instance (a b : V) : Decidable (E a b) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with z|z|z
    · exact Or.inr (Or.inl z)
    · exact Or.inl z
    · exact Or.inr (Or.inr z.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

theorem connected : graph.Connected := by
  refine ⟨fun a b => ?_⟩
  have p (v : V) : graph.Reachable v 0 := by
    by_cases h : v=0
    · subst v; exact .refl _
    · exact (show graph.Adj v 0 from ⟨h,Or.inr (Or.inl rfl)⟩).reachable
  exact (p a).trans (p b).symm

def C : Finset V := {0,1,2,3}

private theorem C_adj : ∀ a b : V, a∈C → b∈C → a≠b → graph.Adj a b := by decide

theorem has_clique : graph.IsNClique 4 C :=
  ⟨fun a ha b hb ab => C_adj a b ha hb ab,by decide⟩

def triangleEdges : Finset (Finset V) := {{1,2},{1,3},{2,3}}
private theorem triangle_complete : ∀ a b : V, graph.Adj a b → 0∉({a,b}:Finset V) →
    ({a,b}:Finset V)∈triangleEdges := by decide

private theorem triangle_intersect :
    ∀ p ∈ triangleEdges, ∀ q ∈ triangleEdges, ¬Disjoint p q := by
  intro p hp q hq
  simp only [triangleEdges,mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> decide

theorem maximum_exact {M : Family V} (m : IsMaximum graph M) : M.card=2 := by
  let label (p : Finset V) : Fin 2 := if 0∈p then 0 else 1
  have one (p : Finset V) (hp : p∈M) (hz : 0∉p) : p∈triangleEdges := by
    obtain ⟨a,b,ab,rfl⟩ := (edge_iff' graph _).mp (m.1 hp)
    exact triangle_complete a b ab hz
  have inj : Set.InjOn label (↑M : Set (Finset V)) := by
    intro p hp q hq eq
    by_contra hn
    have d := m.2.1 p hp q hq hn
    by_cases hp0 : 0∈p <;> by_cases hq0 : 0∈q
    · exact Finset.disjoint_left.mp d hp0 hq0
    · simp [label,hp0,hq0] at eq
    · simp [label,hp0,hq0] at eq
    · exact triangle_intersect p (one p hp hp0) q (one q hq hq0) d
  have ub := Finset.card_le_card_of_injOn label
    (fun p (_ : p∈M) => Finset.mem_univ (label p)) inj
  rw [card_univ,Fintype.card_fin] at ub
  have lb := two_le_of_disjoint_edges graph m
    ((edge_iff' graph _).mpr ⟨0,4,by decide,rfl⟩)
    ((edge_iff' graph _).mpr ⟨1,2,by decide,rfl⟩)
    (by decide : Disjoint ({0,4}:Finset V) {1,2})
  omega

private theorem to_hub (v : V) : graph.dist v 0≤1 := by
  by_cases z : v=0
  · subst v; simp
  · exact (dist_eq_one_iff_adj.mpr (show graph.Adj v 0 from
      ⟨z,Or.inr (Or.inl rfl)⟩)).le

private theorem pair_upper (u v : V) : graph.dist u v≤2 := by
  have b := connected.dist_triangle (u:=u) (v:=0) (w:=v)
  rw [graph.dist_comm (u:=0) (v:=v)] at b
  have a := to_hub u
  have c := to_hub v
  omega

private theorem pair_two {u v : V} (ne : u≠v) (na : ¬graph.Adj u v) : graph.dist u v=2 := by
  have p := connected.pos_dist_of_ne ne
  have u2 := pair_upper u v
  have n1 : graph.dist u v≠1 := fun e=>na (dist_eq_one_iff_adj.mp e)
  omega

theorem triameter_exact : TriangleFreeTriameter.triameter graph=6 := by
  apply le_antisymm
  · simp only [TriangleFreeTriameter.triameter,Finset.sup_le_iff]
    intro a _ b _ c _
    have x := pair_upper a b
    have y := pair_upper a c
    have z := pair_upper b c
    omega
  · have h := TriangleFreeTriameter.le_triameter graph (a:=1) (b:=4) (c:=5)
      (by decide) (by decide) (by decide)
    have h1 := pair_two (u:=1) (v:=4) (by decide) (by decide)
    have h2 := pair_two (u:=1) (v:=5) (by decide) (by decide)
    have h3 := pair_two (u:=4) (v:=5) (by decide) (by decide)
    omega

theorem sharp :
    ∃ M : Family V,IsMaximum graph M ∧ graph.Connected ∧ graph.IsNClique 4 C ∧
      TriangleFreeTriameter.triameter graph+2=4*M.card := by
  obtain ⟨M,m⟩ := exists_maximum graph
  exact ⟨M,m,connected,has_clique,by rw [triameter_exact,maximum_exact m]⟩

#print axioms sharp
end MaximumMatchingAugment.TriameterCliqueSharp
