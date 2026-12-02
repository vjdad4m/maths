import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

/-! Exact counterexamples to three domination bounds in AutoGraphForge's
`results/conjecturing_survivors.json` (target `gamma`, direction `upper`).
The graph is the corona K₅ ⊙ K₁, not an unrestricted invariant tuple.
Its dominating sets meet every core–pendant pair. -/
namespace CoronaSurvivors
open Finset

abbrev V (m : ℕ) := Fin m × Bool

/-- false = clique vertex, true = its pendant leaf. -/
def corona (m : ℕ) : SimpleGraph (V m) where
  Adj x y := (x.2 = false ∧ y.2 = false ∧ x.1 ≠ y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨fun x y h => by
    rcases h with ⟨hx,hy,h⟩|⟨he,h⟩
    · exact Or.inl ⟨hy,hx,h.symm⟩
    · exact Or.inr ⟨he.symm,h.symm⟩⟩
  loopless := ⟨fun x => by simp⟩

instance (m : ℕ) : DecidableRel (corona m).Adj := fun _x _y => inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _)))

def Dominates {α : Type*} [DecidableEq α] (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

/-- On every corona, a dominating set has at least one representative per pair. -/
theorem dominating_lower (m : ℕ) {S : Finset (V m)} (h : Dominates (corona m) S) : m ≤ S.card := by
  have hall : S.image Prod.fst = univ := by
    apply eq_univ_of_forall
    intro i
    rcases h (i,true) with hi | ⟨u,hu,hadj⟩
    · exact mem_image.mpr ⟨(i,true),hi,rfl⟩
    · change (true = false ∧ _ ∧ _) ∨ (i = u.1 ∧ _) at hadj
      rcases hadj with ⟨h,_,_⟩ | ⟨he,_⟩
      · contradiction
      · exact mem_image.mpr ⟨u,hu,he.symm⟩
  have hcard := card_image_le (s:=S) (f:=Prod.fst)
  simpa [hall] using hcard

def cores (m : ℕ) : Finset (V m) := (univ : Finset (Fin m)).image (fun i => (i,false))
theorem cores_card (m : ℕ) : (cores m).card = m := by
  have h : Function.Injective (fun i : Fin m => (i,false)) := fun i j he => congrArg Prod.fst he
  simp [cores, card_image_of_injective _ h]

theorem cores_dominate (m : ℕ) : Dominates (corona m) (cores m) := by
  rintro ⟨i,b⟩
  have hc : (i,false) ∈ cores m := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  cases b
  · exact Or.inl hc
  · exact Or.inr ⟨_,hc,Or.inr ⟨rfl,Bool.noConfusion⟩⟩

private theorem to_core (m : ℕ) (v : V m) : (corona m).Reachable v (v.1,false) := by
  rcases v with ⟨i,b⟩; cases b
  · exact .rfl
  · apply SimpleGraph.Adj.reachable; exact Or.inr ⟨rfl,Bool.noConfusion⟩

theorem connected (m : ℕ) [NeZero m] : (corona m).Connected := by
  constructor
  intro u v
  apply (to_core m u).trans
  apply SimpleGraph.Reachable.trans _ (to_core m v).symm
  by_cases he : u.1 = v.1
  · rw [he]
  · apply SimpleGraph.Adj.reachable; exact Or.inl ⟨rfl,rfl,he⟩

/-- Ordinary arithmetic mean degree, counted by adjacency incidence. -/
def meanDegree {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : ℚ := (∑ v, ((univ.filter (G.Adj v)).card : ℚ)) / (Fintype.card α : ℚ)

theorem mean_five : meanDegree (corona 5) = 3 := by decide +kernel

/-- Explicit mutually compatible witnesses disproving all three source inequalities. -/
theorem three_false_bounds :
    let G := corona 5
    let n : ℕ := Fintype.card (V 5)
    let d := meanDegree G
    G.Connected ∧
    (∃ S : Finset (V 5), Dominates G S ∧ S.card = 5) ∧
    (∀ S : Finset (V 5), Dominates G S →
      ⌈(n : ℚ) / d⌉₊ < S.card ∧
      ⌈((n : ℚ) - 1) / d⌉₊ < S.card ∧
      ⌈(n : ℚ) / (⌈d⌉ : ℤ)⌉₊ < S.card) := by
  dsimp only
  refine ⟨connected 5, ⟨cores 5,cores_dominate 5,cores_card 5⟩, ?_⟩
  intro S hs
  have h := dominating_lower 5 hs
  rw [mean_five]
  have hn : Fintype.card (V 5) = 10 := by decide
  rw [hn]
  norm_num
  have he : ⌈(10 : ℚ) / 3⌉₊ = 4 := by decide +kernel
  omega

#print axioms three_false_bounds
end CoronaSurvivors

namespace CoronaSurvivors

open Finset SimpleGraph

private theorem to_core_short (v : V 5) :
    ∃ p : (corona 5).Walk v (v.1,false), p.length ≤ 1 := by
  obtain ⟨i,b⟩ := v
  cases b
  · exact ⟨.nil,by simp⟩
  · have h : (corona 5).Adj (i,true) (i,false) := Or.inr ⟨rfl,(by decide : true ≠ false)⟩
    exact ⟨.cons h .nil,by simp⟩

private theorem between_cores (i j : Fin 5) :
    ∃ p : (corona 5).Walk (i,false) (j,false), p.length ≤ 1 := by
  by_cases e : i=j
  · subst j
    exact ⟨.nil,by simp⟩
  · have h : (corona 5).Adj (i,false) (j,false) := Or.inl ⟨rfl,rfl,e⟩
    exact ⟨.cons h .nil,by simp⟩

theorem diameter_five_le : (corona 5).diam ≤ 3 := by
  obtain ⟨u,v,ev⟩ := (corona 5).exists_dist_eq_diam
  rw [←ev]
  obtain ⟨p,hp⟩ := to_core_short u
  obtain ⟨q,hq⟩ := to_core_short v
  obtain ⟨r,hr⟩ := between_cores u.1 v.1
  let w := p.append (r.append q.reverse)
  have short : w.length ≤ 3 := by simp [w]; omega
  exact (SimpleGraph.dist_le w).trans short

theorem independence_five_le : (corona 5).indepNum ≤ 5 := by
  classical
  obtain ⟨S,hS⟩ := (corona 5).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  have hi := hS.isIndepSet
  have q : S.card ≤ (Finset.univ : Finset (Fin 5)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst (t := (Finset.univ : Finset (Fin 5)))
    · intro v _
      exact Finset.mem_univ _
    · intro x hx y hy eq
      by_contra h
      have ne : x.2 ≠ y.2 := fun ee => h (Prod.ext eq ee)
      exact hi hx hy h (Or.inr ⟨eq,ne⟩)
  simpa using q

theorem clique_five_le : (corona 5).cliqueNum ≤ 5 := by
  classical
  obtain ⟨S,hS⟩ := (corona 5).exists_isNClique_cliqueNum
  rw [← hS.card_eq]
  have hi := hS.isClique
  by_cases ht : ∃ v ∈ S, v.2=true
  · obtain ⟨u,hu,ut⟩ := ht
    have hc : S ⊆ {u, (u.1,false)} := by
      intro v hv
      by_cases e : v=u
      · simp [e]
      have h := hi hu hv (Ne.symm e)
      change (u.2=false ∧ v.2=false ∧ u.1≠v.1) ∨ (u.1=v.1 ∧ u.2≠v.2) at h
      rcases h with ⟨bad,_,_⟩ | ⟨eq,ne⟩
      · simp [ut] at bad
      have bt : v.2=false := by
        cases vb : v.2
        · rfl
        · exact (ne (ut.trans vb.symm)).elim
      exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext eq.symm bt))
    exact (card_le_card hc).trans ((card_insert_le _ _).trans (by simp : ({(u.1,false)} : Finset (V 5)).card+1 ≤ 5))
  · have hc : S ⊆ cores 5 := by
      intro v hv
      have b : v.2 = false := by
        cases vb : v.2
        · rfl
        · exact (ht ⟨v,hv,vb⟩).elim
      exact mem_image.mpr ⟨v.1,mem_univ _,Prod.ext rfl b.symm⟩
    exact (card_le_card hc).trans (by rw [cores_card])

theorem max_degree_five_le : (corona 5).maxDegree ≤ 5 := by
  apply (corona 5).maxDegree_le_of_forall_degree_le
  decide +kernel

theorem edge_count_five : (corona 5).edgeFinset.card = 15 := by decide +kernel

theorem triangle_count_five : ((corona 5).cliqueFinset 3).card = 10 := by decide +kernel

/-- The same connected graph also refutes three further pilot bounds.
The invariants other than domination are the standard mathlib ones. -/
theorem three_more_false_bounds (S : Finset (V 5)) (hs : Dominates (corona 5) S) :
    let G := corona 5
    let n := Fintype.card (V 5)
    let T := (G.cliqueFinset 3).card
    max G.diam (G.indepNum-1) < S.card ∧
    max ((G.cliqueNum : ℚ)-1) (G.edgeFinset.card/(T : ℚ)) < S.card ∧
    max ((G.maxDegree : ℚ)-1) (n/(T : ℚ)) < S.card := by
  dsimp only
  have h := dominating_lower 5 hs
  have ncard : Fintype.card (V 5) = 10 := by decide
  rw [ncard, edge_count_five, triangle_count_five]
  refine ⟨max_lt ?_ ?_, max_lt ?_ ?_, max_lt ?_ ?_⟩
  · have hd := diameter_five_le
    omega
  · have hi := independence_five_le
    omega
  · have hi : ((corona 5).cliqueNum : ℚ) ≤ 5 := by exact_mod_cast clique_five_le
    have hh : (5:ℚ) ≤ S.card := by exact_mod_cast h
    linarith
  · have hh : (5:ℚ) ≤ S.card := by exact_mod_cast h
    norm_num
    linarith
  · have hi : ((corona 5).maxDegree : ℚ) ≤ 5 := by exact_mod_cast max_degree_five_le
    have hh : (5:ℚ) ≤ S.card := by exact_mod_cast h
    linarith
  · have hh : (5:ℚ) ≤ S.card := by exact_mod_cast h
    norm_num
    linarith

end CoronaSurvivors
#print axioms CoronaSurvivors.three_more_false_bounds
