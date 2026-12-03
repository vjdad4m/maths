import Mathlib.Data.Fin.VecNotation
import MeanMatchingNonplanar

namespace MaximumMatchingAugment.HarmonicMatchingClique
open SimpleGraph Finset MatchingTotal
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev V := Fin 64

def isHub (x : V) : Prop := 4 ≤ x.val ∧ x.val < 9
def isLeaf (x : V) : Prop := 9 ≤ x.val
def leafHub (x : V) : V := ⟨4+(x.val-9)/11,by have := x.isLt; omega⟩

def oneWay (a b : V) : Prop :=
  (a.val < 4 ∧ b.val < 4 ∧ a < b) ∨ (a=0 ∧ isHub b) ∨
    (isHub a ∧ isLeaf b ∧ leafHub b=a)

def E (a b : V) : Prop := oneWay a b ∨ oneWay b a
instance (a b : V) : Decidable (E a b) := by unfold E oneWay isHub isLeaf; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨by
    intro x h
    change oneWay x x ∨ oneWay x x at h
    have e := h.elim id id
    unfold oneWay isHub isLeaf at e
    rcases e with e|e|e
    · exact lt_irrefl _ e.2.2
    · have h0 := congrArg Fin.val e.1
      change x.val=0 at h0
      omega
    · omega⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

private theorem hub_reach : ∀ v : V,v=0 ∨ graph.Adj v 0 ∨
    ∃ w,graph.Adj v w ∧ graph.Adj w 0 := by decide +kernel

theorem connected : graph.Connected := by
  have p (v : V) : graph.Reachable v 0 := by
    rcases hub_reach v with rfl|e|⟨w,e,f⟩
    · exact .rfl
    · exact e.reachable
    · exact e.reachable.trans f.reachable
  exact ⟨fun a b=>(p a).trans (p b).symm⟩

def clique4 : Finset V := {0,1,2,3}

private theorem clique_adj : ∀ a b : V,a∈clique4 → b∈clique4 → a≠b → graph.Adj a b := by decide +kernel

theorem has_clique : graph.IsNClique 4 clique4 :=
  ⟨fun a ha b hb ab=>clique_adj a b ha hb ab,by decide⟩

def hubCover : Finset V := {0,4,5,6,7,8}
def triangleEdges : Finset (Finset V) := {{1,2},{1,3},{2,3}}

private theorem missed_edge : ∀ a b : V, graph.Adj a b →
    Disjoint ({a,b}:Finset V) hubCover → ({a,b}:Finset V)∈triangleEdges := by decide +kernel

private theorem triangle_intersect :
    ∀ p∈triangleEdges,∀ q∈triangleEdges,¬Disjoint p q := by
  intro p hp q hq
  simp only [triangleEdges,mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> decide

theorem matching_cap {M : Family V} (m : IsMaximum graph M) : M.card≤7 := by
  classical
  let f (p : Finset V) : Option (↥hubCover) := if h : (p∩hubCover).Nonempty then
    some ⟨h.choose,(mem_inter.mp h.choose_spec).2⟩ else none
  have triangle (p : Finset V) (hp : p∈M) (h : ¬(p∩hubCover).Nonempty) : p∈triangleEdges := by
    obtain ⟨a,b,e,rfl⟩ := (edge_iff' graph _).mp (m.1 hp)
    apply missed_edge a b e
    exact disjoint_left.mpr fun x hx hx'=>h ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩
  have inj : Set.InjOn f (↑M : Set (Finset V)) := by
    intro p hp q hq eq
    by_contra ne
    have d := m.2.1 _ hp _ hq ne
    by_cases pn : (p∩hubCover).Nonempty <;> by_cases qn : (q∩hubCover).Nonempty
    · simp only [f,dif_pos pn,dif_pos qn,Option.some.injEq,Subtype.mk.injEq] at eq
      exact disjoint_left.mp d (mem_inter.mp pn.choose_spec).1
        (eq.symm ▸ (mem_inter.mp qn.choose_spec).1)
    · simp [f,pn,qn] at eq
    · simp [f,pn,qn] at eq
    · exact triangle_intersect p (triangle p hp pn) q (triangle q hq qn) d
  have h := Finset.card_le_card_of_injOn f (fun p (_ : p∈M)=>Finset.mem_univ (f p)) inj
  rw [card_univ,Fintype.card_option,Fintype.card_coe] at h
  have hc : hubCover.card=6 := by decide
  omega

def pmLeft : Fin 7 → V := ![0,2,4,5,6,7,8]
def pmRight : Fin 7 → V := ![1,3,9,20,31,42,53]
def pmEdge (i : Fin 7) : Finset V := {pmLeft i,pmRight i}

private theorem pmAdj : ∀ i,graph.Adj (pmLeft i) (pmRight i) := by decide
private theorem pmInjective : Function.Injective pmEdge := by decide +revert
private theorem pmDisjoint : ∀ i j,i≠j → Disjoint (pmEdge i) (pmEdge j) := by decide

theorem matching_exact {M : Family V} (m : IsMaximum graph M) : M.card=7 := by
  let N := (univ : Finset (Fin 7)).map ⟨pmEdge,pmInjective⟩
  have ns : N⊆edges graph := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact (edge_iff' graph _).mpr ⟨pmLeft i,pmRight i,pmAdj i,rfl⟩
  have nm : Matching N := by
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    obtain ⟨j,_,rfl⟩ := mem_map.mp hq
    exact pmDisjoint i j (fun e=>ne (congrArg pmEdge e))
  have lb := m.2.2 _ ns nm
  simp only [N,card_map,card_univ,Fintype.card_fin] at lb
  have ub := matching_cap m
  omega

theorem harmonic_exact : MeanMatchingNonplanar.harmonicIndex graph=(3005/286 : ℚ) := by
  decide +kernel

theorem row5105_counterexample :
    ∃ M : Family V, IsMaximum graph M ∧ graph.Connected ∧ graph.IsNClique 4 clique4 ∧
      (M.card : ℚ)≤(2/3 : ℚ)*MeanMatchingNonplanar.harmonicIndex graph := by
  obtain ⟨M,m⟩ := exists_maximum graph
  have b : (M.card : ℚ)≤7 := by exact_mod_cast matching_cap m
  refine ⟨M,m,connected,has_clique,b.trans ?_⟩
  rw [harmonic_exact]
  norm_num

#print axioms matching_exact
#print axioms row5105_counterexample
end MaximumMatchingAugment.HarmonicMatchingClique
