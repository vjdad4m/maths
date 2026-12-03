import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases

/-! The 17-vertex Paley Ramsey graph and small common antipode certificates. -/
namespace PaleySeventeen
open SimpleGraph Finset
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000

abbrev V := Fin 17

private def squareDiff (a b : V) : Prop :=
  (17+b.val-a.val)%17∈({1,2,4,8,9,13,15,16}:Finset ℕ)
private instance (a b : V) : Decidable (squareDiff a b) := by unfold squareDiff; infer_instance
private theorem symmetry : ∀ a b : V,squareDiff a b → squareDiff b a := by decide +kernel
private theorem no_loop : ∀ a : V,¬squareDiff a a := by decide +kernel

def G : SimpleGraph V where
  Adj := squareDiff
  symm := ⟨symmetry⟩
  loopless := ⟨no_loop⟩

instance : DecidableRel G.Adj := fun _ _=>inferInstanceAs (Decidable (squareDiff _ _))

def anti (a b : V) : Prop := a≠b ∧ ¬G.Adj a b
instance (a b : V) : Decidable (anti a b) := by unfold anti; infer_instance

theorem anti_flip {a b : V} (h : anti a b) : anti b a := ⟨h.1.symm,fun e=>h.2 e.symm⟩

def sharedAnti (a b : V) : Finset V := univ.filter (fun v=>anti a v ∧ anti b v)
def tripleAnti (a b c : V) : Finset V := univ.filter (fun v=>anti a v ∧ anti b v ∧ anti c v)
def tripleAdj (a b c : V) : Finset V := univ.filter (fun v=>G.Adj a v ∧ G.Adj b v ∧ G.Adj c v)

theorem triple_anti_cap : ∀ a b c : V,a≠b → a≠c → b≠c → (tripleAnti a b c).card≤2 := by
  decide +kernel

private theorem triple_anti_ind : ∀ a b c : V,anti a b → anti a c → anti b c → tripleAnti a b c=∅ := by
  decide +kernel

private theorem triple_adj_clique : ∀ a b c : V,G.Adj a b → G.Adj a c → G.Adj b c → tripleAdj a b c=∅ := by
  decide +kernel

/-- The common antipodes of any distinct pair induce at most two vertices
of relative degree at least 2 in the complement graph. -/
theorem antipode_degree_cap : ∀ a b : V,a≠b →
    ((sharedAnti a b).filter (fun x=>2≤((sharedAnti a b).filter (anti x)).card)).card≤2 := by
  decide +kernel

theorem no_four_anti (a b c d : V) (ab : anti a b) (ac : anti a c) (ad : anti a d)
    (bc : anti b c) (bd : anti b d) (cd : anti c d) : False := by
  have t : d∈tripleAnti a b c := mem_filter.mpr ⟨mem_univ _,ad,bd,cd⟩
  rw [triple_anti_ind a b c ab ac bc] at t
  exact notMem_empty _ t

theorem no_four_adj (a b c d : V) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  have t : d∈tripleAdj a b c := mem_filter.mpr ⟨mem_univ _,ad,bd,cd⟩
  rw [triple_adj_clique a b c ab ac bc] at t
  exact notMem_empty _ t

theorem independence_three : G.indepNum=3 := by
  obtain ⟨S,hS⟩ := G.exists_isNIndepSet_indepNum
  have cap : S.card≤3 := by
    by_contra! high
    obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp high
    have non (x y : V) (hx : x∈S) (hy : y∈S) (ne : x≠y) : anti x y :=
      ⟨ne,hS.isIndepSet hx hy ne⟩
    exact no_four_anti a b c d (non a b ha hb ab) (non a c ha hc ac) (non a d ha hd ad)
      (non b c hb hc bc) (non b d hb hd bd) (non c d hc hd cd)
  have le : G.indepNum≤3 := hS.card_eq ▸ cap
  let I : Finset V := {0,3,6}
  have check : ∀ x y : V,x∈I → y∈I → ¬G.Adj x y := by decide +kernel
  have ind : G.IsIndepSet (I : Set V) := fun _ a _ b _=>check _ _ a b
  have sz : I.card=3 := by decide +kernel
  have low := ind.card_le_indepNum
  rw [sz] at low
  exact le_antisymm le low

theorem clique_le_three : G.cliqueNum≤3 := by
  obtain ⟨S,hS⟩ := G.exists_isNClique_cliqueNum
  rw [←hS.card_eq]
  by_contra! big
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp big
  exact no_four_adj a b c d (hS.isClique ha hb ab) (hS.isClique ha hc ac)
    (hS.isClique ha hd ad) (hS.isClique hb hc bc) (hS.isClique hb hd bd) (hS.isClique hc hd cd)

theorem connected : G.Connected := by
  have below : ∀ v : V,v≠0 → ∃ u : V,u<v ∧ G.Adj u v := by decide +kernel
  have reach (n : ℕ) : ∀ v : V,v.val=n → G.Reachable (0:V) v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hx
      by_cases z : v=0
      · subst v
        exact .rfl
      · obtain ⟨u,hu,e⟩ := below v z
        exact (ih u.val (hx ▸ hu) u rfl).trans e.reachable
  exact ⟨fun a b=>(reach a.val a rfl).symm.trans (reach b.val b rfl)⟩

#print axioms independence_three
#print axioms clique_le_three
#print axioms antipode_degree_cap
end PaleySeventeen
