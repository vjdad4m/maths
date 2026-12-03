import MaximalEdgeBudget
import MatchingMetricBase
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MaximumMatchingAugment.DiamondCycleRadius
open SimpleGraph Finset MatchingTotal
set_option maxHeartbeats 0
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

abbrev V := Fin 24

def forwards (a b : V) : Prop :=
  (a.val/4=b.val/4 ∧ a.val<b.val ∧ ¬(a.val%4=0 ∧ b.val%4=1)) ∨
    (a.val%4=1 ∧ b.val%4=0 ∧ (a.val/4+1)%6=b.val/4)

instance (a b : V) : Decidable (forwards a b) := by unfold forwards; infer_instance

def graph : SimpleGraph V where
  Adj a b := forwards a b ∨ forwards b a
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun a h=>by
    rcases h with h|h <;> change forwards a a at h <;> unfold forwards at h <;>
      rcases h with ⟨_,h,_⟩|⟨h,i,_⟩ <;> omega⟩

instance : DecidableRel graph.Adj :=
  fun a b=>show Decidable (forwards a b ∨ forwards b a) by infer_instance

def coord (a : V) : ℕ := 3*(a.val/4)+
  (if a.val%4=0 then 0 else if a.val%4=1 then 2 else 1)

def D (a b : V) : ℕ :=
  let v := (coord a-coord b)+(coord b-coord a)
  min v (18-v)

private theorem limiting_step (a : V) : ∀ b c, graph.Adj b c → D a c≤D a b+1 := by
  fin_cases a <;> decide

private theorem anti : ∀ a : V,∃ b : V,D a b=9 := by decide
private theorem d_zero (a : V) : D a a=0 := by simp [D]
private theorem cap : ∀ a : V,D 0 a≤9 := by decide

private theorem walk_lower {a b : V} (p : graph.Walk a b) : D a b≤p.length := by
  have bnd {x y : V} (q : graph.Walk x y) : D a y≤D a x+q.length := by
    induction q with
    | nil => simp
    | @cons x w y e q ih =>
      have s := limiting_step a x w e
      simp only [Walk.length_cons]
      omega
  simpa only [d_zero,zero_add] using bnd p

private theorem step_to_zero : ∀ a : V,a≠0 →
    ∃ b : V, graph.Adj b a ∧ D 0 b+1=D 0 a := by decide

private theorem short_from_zero (a : V) : ∃ p : graph.Walk 0 a,p.length≤D 0 a := by
  by_cases z : a=0
  · subst a
    exact ⟨.nil,Nat.zero_le _⟩
  · obtain ⟨b,e,d⟩ := step_to_zero a z
    obtain ⟨p,hp⟩ := short_from_zero b
    exact ⟨p.concat e,by simp only [Walk.length_concat]; omega⟩
termination_by D 0 a
decreasing_by omega

theorem connected : graph.Connected := by
  refine ⟨fun a b=>?_⟩
  obtain ⟨p,_⟩ := short_from_zero a
  obtain ⟨q,_⟩ := short_from_zero b
  exact p.reachable.symm.trans q.reachable

theorem radius_exact : MatchingMetricBase.radius graph=9 := by
  have upper : MatchingMetricBase.eccentricity graph 0≤9 := by
    unfold MatchingMetricBase.eccentricity
    exact Finset.sup_le (s:=(univ:Finset V)) (f:=graph.dist 0) (fun a _=>by
      obtain ⟨p,hp⟩ := short_from_zero a
      exact (graph.dist_le p).trans (hp.trans (cap a)))
  have edge : MatchingMetricBase.radius graph≤MatchingMetricBase.eccentricity graph 0 :=
    Nat.sInf_le (Set.mem_range_self _)
  have lower (a : V) : 9≤MatchingMetricBase.eccentricity graph a := by
    obtain ⟨b,he⟩ := anti a
    obtain ⟨p,hp⟩ := connected.exists_walk_length_eq_dist a b
    have d := walk_lower p
    rw [he,hp] at d
    exact d.trans (le_sup (mem_univ b))
  obtain ⟨a,ha⟩ := Nat.sInf_mem (Set.range_nonempty (MatchingMetricBase.eccentricity graph))
  change MatchingMetricBase.eccentricity graph a=MatchingMetricBase.radius graph at ha
  exact le_antisymm (edge.trans upper) (ha ▸ lower a)

theorem cubic : graph.IsRegularOfDegree 3 := by unfold IsRegularOfDegree; decide

def match8 : Family V := {{2,3},{4,7},{5,8},{9,11},{14,15},{16,19},{17,20},{21,23}}

private theorem cover : ∀ a b,graph.Adj a b → ∃ p∈match8,¬Disjoint ({a,b}:Finset V) p := by
  intro a
  fin_cases a <;> decide

theorem maximal : MaxMatching (edges graph) match8 := by
  refine ⟨by decide,?_ ,?_⟩
  · intro p hp q hq ne
    simp only [match8,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | decide | exact (ne rfl).elim
  · intro p hp
    obtain ⟨a,b,e,rfl⟩ := (edge_iff' graph _).mp hp
    exact cover a b e

theorem minimum_exact : match8.card=8 ∧ ∀ T,MaxMatching (edges graph) T → 8≤T.card := by
  refine ⟨by decide,?_⟩
  intro T h
  have b := MaximalEdgeBudget.cubic_budget graph h cubic
  rw [Fintype.card_fin] at b
  omega

theorem row5197_counterexample :
    graph.Connected ∧ graph.IsRegularOfDegree 3 ∧ ∃ M,MaxMatching (edges graph) M ∧
      M.card<MatchingMetricBase.radius graph := by
  exact ⟨connected,cubic,match8,maximal,by rw [minimum_exact.1,radius_exact]; decide⟩

#print axioms radius_exact
#print axioms minimum_exact
#print axioms row5197_counterexample
end MaximumMatchingAugment.DiamondCycleRadius
