import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.VecNotation
import BurningHeight
import TriangleFreeTriameter
import ClawFreeCoverSharp

namespace MaximumMatchingAugment.TriameterTreeMatch
open SimpleGraph Finset MatchingTotal

abbrev V := Fin 18

def parent : V → V := ![0,0,1,0,3,0,5,0,7,0,9,0,11,0,13,0,15,16]
def height : V → ℕ := ![0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,3]

def E (x y : V) : Prop := (x<y ∧ parent y=x) ∨ (y<x ∧ parent x=y)
instance (x y : V) : Decidable (E x y) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x => by simp [E]⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

private theorem parent_data : ∀ x : V,x≠0 → graph.Adj x (parent x) ∧
    (parent x).val<x.val ∧ height (parent x)+1=height x := by decide

private theorem to_root (v : V) : ∃ p : graph.Walk v 0,p.length=height v := by
  induction e : v.val using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases v0 : v=0
    · subst v
      exact ⟨.nil,by rfl⟩
    obtain ⟨adj,lt,dep⟩ := parent_data v v0
    obtain ⟨p,hp⟩ := ih (parent v).val (e ▸ lt) (parent v) rfl
    exact ⟨.cons adj p,by rw [Walk.length_cons,hp,dep]⟩

theorem connected : graph.Connected :=
  ⟨fun a b=>(to_root a).choose.reachable.trans (to_root b).choose.reachable.symm⟩

-- The maximal-index cycle obstruction is reused from BranchedTree (row 2334).
/-- In any cycle, its largest vertex has two distinct smaller neighbors.
This is impossible when each vertex has at most one downward edge. -/
theorem acyclic_of_unique_lower {W : Type*} [Fintype W] [LinearOrder W]
    {G : SimpleGraph W} (h : ∀ ⦃v a b⦄, G.Adj v a → G.Adj v b → a < v → b < v → a = b) :
    G.IsAcyclic := by
  classical
  intro v p hp
  obtain ⟨z,hz,hmax⟩ := p.support.toFinset.exists_max_image id
    ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  have htwo := hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hz)
  obtain ⟨x,hx,y,hy,hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp (by omega :
    1 < (p.toSubgraph.neighborSet z).ncard)
  have lower (a : W) (ha : p.toSubgraph.Adj z a) : a < z :=
    lt_of_le_of_ne (hmax a (List.mem_toFinset.mpr
      (Walk.mem_support_of_adj_toSubgraph ha.symm))) ha.adj_sub.ne.symm
  exact hne (h hx.adj_sub hy.adj_sub (lower x hx) (lower y hy))

theorem acyclic : graph.IsAcyclic := by
  apply acyclic_of_unique_lower
  intro v a b hva hvb hav hbv
  change E v a at hva
  change E v b at hvb
  rcases hva with ⟨hva, _⟩ | ⟨_, ha⟩
  · exact False.elim (not_lt_of_gt hav hva)
  rcases hvb with ⟨hvb, _⟩ | ⟨_, hb⟩
  · exact False.elim (not_lt_of_gt hbv hvb)
  exact ha.symm.trans hb

private theorem dist_upper (a b : V) : graph.dist a b≤height a+height b := by
  obtain ⟨p,hp⟩ := to_root a
  obtain ⟨q,hq⟩ := to_root b
  have x := graph.dist_le (p.append q.reverse)
  rwa [Walk.length_append,Walk.length_reverse,hp,hq] at x

private theorem one_high : ∀ x : V,height x≤2 ∨ x=17 := by decide
private theorem cap3 : ∀ x : V,height x≤3 := by decide

private theorem distinct_heights {a b c : V} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    height a+height b+height c≤7 := by
  have x := cap3 a
  have y := cap3 b
  have z := cap3 c
  rcases one_high a with h|rfl <;> rcases one_high b with j|rfl <;> rcases one_high c with k|rfl
  all_goals first | exact (ab rfl).elim | exact (ac rfl).elim | exact (bc rfl).elim | omega

private theorem upper : TriangleFreeTriameter.triameter graph≤14 := by
  simp only [TriangleFreeTriameter.triameter,Finset.sup_le_iff]
  intro a _ b hb c hc
  have e := distinct_heights (Ne.symm (ne_of_mem_erase hb))
    (Ne.symm (ne_of_mem_erase (mem_of_mem_erase hc))) (Ne.symm (ne_of_mem_erase hc))
  have p := dist_upper a b
  have q := dist_upper b c
  have r := dist_upper a c
  omega

def phiL (v : V) : ℕ := if 15≤v.val then 3+height v else 3-height v
def phiA (v : V) : ℕ := if v=1 ∨ v=2 then 3+height v else 3-height v

private theorem Lstep : ∀ a b,graph.Adj a b →
    phiL a≤phiL b+1 ∧ phiL b≤phiL a+1 := by decide
private theorem Astep : ∀ a b,graph.Adj a b →
    phiA a≤phiA b+1 ∧ phiA b≤phiA a+1 := by decide

private theorem gap (f : V→ℕ) (step : ∀ {a b},graph.Adj a b→f a≤f b+1 ∧ f b≤f a+1)
    (a b : V) : f a≤f b+graph.dist a b ∧ f b≤f a+graph.dist a b := by
  obtain ⟨p,hp⟩ := connected.exists_walk_length_eq_dist a b
  simpa only [hp] using BurningHeight.walk_height graph f step p

theorem tri_exact : TriangleFreeTriameter.triameter graph=14 := by
  apply upper.antisymm
  have lo := TriangleFreeTriameter.le_triameter graph (a:=17) (b:=2) (c:=4)
    (by decide) (by decide) (by decide)
  have a := (gap phiL (fun e=>Lstep _ _ e) 17 2).1
  have b := (gap phiA (fun e=>Astep _ _ e) 2 4).1
  have c := (gap phiL (fun e=>Lstep _ _ e) 17 4).1
  change 6 ≤ 1 + graph.dist 17 2 at a
  change 5 ≤ 1 + graph.dist 2 4 at b
  change 6 ≤ 1 + graph.dist 17 4 at c
  omega

def pair : Fin 9 → Finset V :=
  ![{1,2},{3,4},{5,6},{7,8},{9,10},{11,12},{13,14},{0,15},{16,17}]

private theorem pair_inj : Function.Injective pair := by decide +revert
private theorem pair_dis : ∀ a b,a≠b→Disjoint (pair a) (pair b) := by decide
private theorem pair_valid :
    ∀ i : Fin 9, ∃ a b,graph.Adj a b ∧ pair i={a,b} := by decide

theorem matching_exact {M : Family V} (m : IsMaximum graph M) : M.card=9 := by
  let N := (univ : Finset (Fin 9)).map ⟨pair,pair_inj⟩
  have ns : N⊆edges graph := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact (edge_iff' graph _).mpr (pair_valid i)
  have nm : Matching N := by
    intro p hp q hq pq
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    obtain ⟨j,_,rfl⟩ := mem_map.mp hq
    exact pair_dis i j (fun e=>pq (congrArg pair e))
  have lb := m.2.2 N ns nm
  simp only [N,card_map,card_univ,Fintype.card_fin] at lb
  have ub := card_le_univ (used M)
  rw [used_card_eq graph m,Fintype.card_fin] at ub
  omega

theorem row5092_counterexample :
    ∃ M : Family V,IsMaximum graph M ∧ graph.IsTree ∧
      4*M.card+6=3*TriangleFreeTriameter.triameter graph := by
  obtain ⟨M,m⟩ := exists_maximum graph
  exact ⟨M,m,⟨connected,acyclic⟩,by rw [matching_exact m,tri_exact]⟩

#print axioms row5092_counterexample
end MaximumMatchingAugment.TriameterTreeMatch
