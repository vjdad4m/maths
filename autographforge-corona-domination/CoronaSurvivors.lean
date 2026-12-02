import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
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

namespace CoronaSurvivors

open Finset SimpleGraph
open scoped BigOperators

/-- An eigenvector of the usual real adjacency operator, using neighbour sums. -/
def AdjEigen {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) : Prop :=
  ∃ f : V → ℝ, (∃ v, f v ≠ 0) ∧ ∀ v, (∑ j ∈ univ.filter (G.Adj v), f j) = lam * f v

private theorem abs_eigen_le_of_weighted_rows {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam C : ℝ} (h : AdjEigen G lam)
    (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (hrow : ∀ i, (∑ j ∈ univ.filter (G.Adj i), w j) ≤ C * w i) :
    |lam| ≤ C := by
  classical
  obtain ⟨f,hnz,he⟩ := h
  obtain ⟨z,hz⟩ := hnz
  let R : V → ℝ := fun i => |f i| / w i
  obtain ⟨i,_,best⟩ := Finset.exists_max_image (univ : Finset V) R ⟨z,mem_univ _⟩
  have pos : 0 < R i :=
    (div_pos (abs_pos.mpr hz) (hw z)).trans_le (best z (mem_univ _))
  have fe : R i * w i = |f i| := by dsimp [R]; exact div_mul_cancel₀ _ (hw i).ne'
  have fi : 0 < |f i| := fe ▸ mul_pos pos (hw i)
  refine le_of_mul_le_mul_right ?_ fi
  calc
    |lam| * |f i| = |(∑ j ∈ univ.filter (G.Adj i), f j)| := by rw [he i,abs_mul]
    _ ≤ ∑ j ∈ univ.filter (G.Adj i), |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ univ.filter (G.Adj i), R i * w j := by
      exact Finset.sum_le_sum (fun j _ => (div_le_iff₀ (hw j)).mp (best j (mem_univ _)))
    _ = R i * (∑ j ∈ univ.filter (G.Adj i), w j) := by rw [Finset.mul_sum]
    _ ≤ R i * (C * w i) := mul_le_mul_of_nonneg_left (hrow i) pos.le
    _ = C * |f i| := by rw [←fe]; ring

private def two_weights (a b : ℝ) (i : V 5) : ℝ := if i.2 then b else a

private theorem uniform_rows (a b : ℝ) (i : V 5) :
    (∑ j ∈ univ.filter ((corona 5).Adj i), two_weights a b j) =
      if i.2 then a else 4*a+b := by
  obtain ⟨k,s⟩ := i
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  cases s <;> fin_cases k <;>
    simp [Fin.sum_univ_succ,corona,two_weights] <;> ring

/-- The maximum real adjacency eigenvalue is exactly 2+√5. -/
theorem spectral_five_exact :
    IsGreatest {lam : ℝ | AdjEigen (corona 5) lam} (2 + Real.sqrt 5) := by
  let ρ := 2+Real.sqrt 5
  have sr0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have sr2 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have pos : 0<ρ := by dsimp [ρ]; linarith
  have rho_poly : 4*ρ+1=ρ*ρ := by dsimp [ρ]; nlinarith
  let w := two_weights ρ 1
  have wp (i : V 5) : 0<w i := by
    obtain ⟨k,b⟩ := i
    cases b <;> simp [w,two_weights,pos]
  have hw (i : V 5) : (∑ j ∈ univ.filter ((corona 5).Adj i), w j) = ρ*w i := by
    rw [uniform_rows]
    obtain ⟨k,b⟩ := i
    cases b <;> simp [w,two_weights,rho_poly]
  constructor
  · exact ⟨w,⟨(0,false),(wp _).ne'⟩,hw⟩
  · intro lam h
    exact (le_abs_self lam).trans
      (abs_eigen_le_of_weighted_rows (corona 5) h w wp (fun i => (hw i).le))

theorem min_degree_five_le : (corona 5).minDegree ≤ 1 := by
  have d : (corona 5).degree (0,true) = 1 := by decide +kernel
  exact ((corona 5).minDegree_le_degree (0,true)).trans d.le

theorem two_spectral_bounds_false (S : Finset (V 5)) (hs : Dominates (corona 5) S)
    (ρ : ℝ) (hρ : IsGreatest {lam : ℝ | AdjEigen (corona 5) lam} ρ) :
    let G := corona 5
    let T := (G.cliqueFinset 3).card
    max (⌊ρ⌋ : ℝ) ((Fintype.card (V 5) : ℝ)/T) < S.card ∧
    ((G.minDegree : ℝ)/T + ρ) < S.card := by
  have e : ρ = 2+Real.sqrt 5 := hρ.unique spectral_five_exact
  dsimp only
  rw [triangle_count_five]
  have sz : (Fintype.card (V 5) : ℝ) = 10 := by norm_num
  rw [sz]
  have h : (5:ℝ) ≤ S.card := by exact_mod_cast dominating_lower 5 hs
  have hmin : ((corona 5).minDegree : ℝ) ≤ 1 := by exact_mod_cast min_degree_five_le
  have sr0 := Real.sqrt_nonneg 5
  have sr2 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hlt : ρ < 9/2 := by rw [e]; nlinarith
  have fl : ⌊ρ⌋ < 5 := (Int.floor_lt).mpr (by push_cast; linarith)
  have fl' : (⌊ρ⌋ : ℝ) ≤ 4 := by exact_mod_cast (show ⌊ρ⌋ ≤ 4 by omega)
  constructor
  · exact max_lt (by linarith) (by linarith)
  · linarith

/-- Same graph, two bounds with spectral radius itself as the target. -/
theorem spectral_target_bounds_false (gamma : ℕ)
    (hg : IsLeast {k : ℕ | ∃ S : Finset (V 5), Dominates (corona 5) S ∧ S.card=k} gamma)
    (ρ : ℝ) (hρ : IsGreatest {lam : ℝ | AdjEigen (corona 5) lam} ρ) :
    let G := corona 5
    ((Fintype.card (V 5) : ℝ)^2) / ((gamma : ℝ)*G.maxDegree) < ρ ∧
    ρ < min (gamma : ℝ) ((G.cliqueFinset 3).card : ℝ) := by
  have g : IsLeast {k : ℕ | ∃ S : Finset (V 5), Dominates (corona 5) S ∧ S.card=k} 5 := by
    refine ⟨⟨cores 5,cores_dominate 5,cores_card 5⟩,?_⟩
    rintro k ⟨S,hs,hc⟩
    exact hc ▸ dominating_lower 5 hs
  have eg : gamma=5 := hg.unique g
  have mx : (corona 5).maxDegree=5 := by
    have d : (corona 5).degree (0,false)=5 := by decide +kernel
    exact le_antisymm max_degree_five_le (d ▸ (corona 5).degree_le_maxDegree (0,false))
  have er : ρ = 2+Real.sqrt 5 := hρ.unique spectral_five_exact
  dsimp only
  rw [eg,mx,triangle_count_five,er]
  have sr0 := Real.sqrt_nonneg 5
  have sr2 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  norm_num
  constructor <;> nlinarith

end CoronaSurvivors
#print axioms CoronaSurvivors.two_spectral_bounds_false
#print axioms CoronaSurvivors.spectral_target_bounds_false

namespace CoronaSurvivors
open Finset

theorem core_clique (m : ℕ) : (corona m).IsNClique m (cores m) := by
  refine ⟨?_, cores_card m⟩
  intro i hi j hj h
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,rfl⟩ := mem_image.mp hj
  exact Or.inl ⟨rfl,rfl,fun e => h (Prod.ext e rfl)⟩

theorem gamma_exact (m : ℕ) :
    IsLeast {k : ℕ | ∃ S : Finset (V m), Dominates (corona m) S ∧ S.card=k} m := by
  refine ⟨⟨cores m,cores_dominate m,cores_card m⟩,?_⟩
  rintro k ⟨S,hs,hc⟩
  exact hc ▸ dominating_lower m hs

/-- Falsifiers for pilot entries 29, 191, and 206. -/
theorem three_other_spectral_bounds_false (gamma : ℕ)
    (hg : IsLeast {k : ℕ | ∃ S : Finset (V 5), Dominates (corona 5) S ∧ S.card=k} gamma)
    (ρ : ℝ) (hρ : IsGreatest {lam : ℝ | AdjEigen (corona 5) lam} ρ) :
    let G := corona 5
    let T := (G.cliqueFinset 3).card
    (G.indepNum : ℝ)/T + ρ - 1 < gamma ∧
    ρ < min (gamma : ℝ) ((1/4:ℝ)*(G.cliqueNum : ℝ)^2) ∧
    ρ < -(G.minDegree : ℝ)/T + gamma := by
  have eg : gamma=5 := hg.unique (gamma_exact 5)
  have er : ρ = 2+Real.sqrt 5 := hρ.unique spectral_five_exact
  dsimp only
  rw [eg,triangle_count_five,er]
  have ha : ((corona 5).indepNum : ℝ) ≤ 5 := by exact_mod_cast independence_five_le
  have hw : (5:ℝ) ≤ (corona 5).cliqueNum := by
    exact_mod_cast ((core_clique 5).card_eq ▸ (core_clique 5).isClique.card_le_cliqueNum)
  have hd : ((corona 5).minDegree : ℝ) ≤ 1 := by exact_mod_cast min_degree_five_le
  have sr0 := Real.sqrt_nonneg 5
  have sr2 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 5 < (5/2:ℝ) := by nlinarith
  have hs : (25:ℝ) ≤ ((corona 5).cliqueNum : ℝ)^2 := by nlinarith
  constructor
  · linarith
  constructor
  · exact lt_min (by norm_num; linarith) (by linarith)
  · linarith

/-- A matching of size k is a family of k edges with distinct endpoints. -/
def MatchingSize {α : Type*} (G : SimpleGraph α) (k : ℕ) : Prop :=
  ∃ f : Fin k × Bool → α, Function.Injective f ∧ ∀ i, G.Adj (f (i,false)) (f (i,true))

theorem matching_exact (m : ℕ) : IsGreatest {k : ℕ | MatchingSize (corona m) k} m := by
  refine ⟨⟨id,fun _ _ h => h,fun _ => Or.inr ⟨rfl,Bool.noConfusion⟩⟩,?_⟩
  rintro k ⟨f,hf,_⟩
  have h := Fintype.card_le_of_injective f hf
  simp at h
  omega

/-- Falsifier for pilot entry 262. -/
theorem matching_bound_false (nu gamma : ℕ)
    (hn : IsGreatest {k : ℕ | MatchingSize (corona 6) k} nu)
    (hg : IsLeast {k : ℕ | ∃ S : Finset (V 6), Dominates (corona 6) S ∧ S.card=k} gamma) :
    (nu : ℝ) < min ((gamma : ℝ) + 1) ((1/2:ℝ)*((corona 6).cliqueFinset 3).card : ℝ) := by
  have h : ((corona 6).cliqueFinset 3).card = 20 := by decide +kernel
  rw [hn.unique (matching_exact 6), hg.unique (gamma_exact 6), h]
  norm_num

end CoronaSurvivors
#print axioms CoronaSurvivors.three_other_spectral_bounds_false
#print axioms CoronaSurvivors.matching_bound_false
namespace CoronaSurvivors
open Finset
open scoped ENat

theorem chromatic_nine : (corona 9).chromaticNumber = 9 := by
  apply le_antisymm
  · apply SimpleGraph.Colorable.chromaticNumber_le
    refine ⟨SimpleGraph.Coloring.mk (fun v : V 9 => if v.2 then v.1 + 1 else v.1) ?_⟩
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    change (b = false ∧ c = false ∧ i ≠ j) ∨ (i = j ∧ b ≠ c) at h
    rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,h⟩
    · simpa using h
    · cases b <;> cases c
      · exact (h rfl).elim
      · change i ≠ i+1
        exact (show ∀ x : Fin 9, x ≠ x + 1 by decide +kernel) i
      · change i+1 ≠ i
        exact Ne.symm ((show ∀ x : Fin 9, x ≠ x + 1 by decide +kernel) i)
      · exact (h rfl).elim
  · apply SimpleGraph.le_chromaticNumber_iff_colorable.mpr
    rintro m ⟨c⟩
    have hc : Function.Injective (fun i : Fin 9 => c (i,false)) := by
      intro i j h
      by_contra hn
      exact (c.valid (show (corona 9).Adj (i,false) (j,false) from Or.inl ⟨rfl,rfl,hn⟩)) h
    simpa using Fintype.card_le_of_injective _ hc

theorem clique_nine : (corona 9).cliqueNum = 9 := by
  apply le_antisymm
  · exact_mod_cast ((corona 9).cliqueNum_le_chromaticNumber.trans (le_of_eq chromatic_nine))
  · have hc : (corona 9).IsNClique 9 (cores 9) := by
      refine ⟨?_, cores_card 9⟩
      intro i hi j hj h
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,rfl⟩ := mem_image.mp hj
      exact Or.inl ⟨rfl,rfl,fun e => h (Prod.ext e rfl)⟩
    exact hc.card_eq ▸ hc.isClique.card_le_cliqueNum

theorem power_bound_false :
    ∃ G : SimpleGraph (V 9), G.Connected ∧
      ∃ (chi omega : ℕ), G.chromaticNumber = chi ∧ G.cliqueNum = omega ∧
        ∀ S : Finset (V 9), Dominates G S →
          ((Fintype.card (V 9) : ℝ) / chi) ^ Real.sqrt omega < (S.card : ℝ) := by
  refine ⟨corona 9, connected 9, 9, 9, chromatic_nine, clique_nine, ?_⟩
  intro S hs
  have hd : (9 : ℝ) ≤ S.card := by exact_mod_cast dominating_lower 9 hs
  have hz : Real.sqrt (↑(9 : ℕ)) = 3 := by
    rw [show (↑(9 : ℕ) : ℝ) = (3:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : 0 ≤ (3:ℝ))]
  rw [hz, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num [Fintype.card_prod] at *
  linarith

#print axioms power_bound_false
end CoronaSurvivors

namespace CoronaSurvivors
open Finset

/-- An eigenvalue of the real graph Laplacian D-A. -/
def LaplEigen {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) : Prop :=
  ∃ f : V → ℝ, (∃ i, f i ≠ 0) ∧
    ∀ i, (∑ j ∈ univ.filter (G.Adj i), (f i-f j)) = lam*f i

theorem lapl_eigen_nonneg {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ} (h : LaplEigen G lam) : 0 ≤ lam := by
  obtain ⟨f,⟨j,hj⟩,he⟩ := h
  obtain ⟨i,_,best⟩ := Finset.exists_max_image (univ : Finset V) (fun u => |f u|) ⟨j,mem_univ _⟩
  have pos : 0 < |f i| := (abs_pos.mpr hj).trans_le (best j (mem_univ _))
  have hi : f i ≠ 0 := abs_pos.mp pos
  rcases lt_or_gt_of_ne hi with hn|hp
  · have hs : (∑ u ∈ univ.filter (G.Adj i), (f i-f u)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro u _
      have h := (abs_le.mp (best u (mem_univ _))).1
      rw [abs_of_neg hn,neg_neg] at h
      exact sub_nonpos.mpr h
    rw [he i] at hs
    by_contra! h
    exact (not_lt_of_ge hs) (mul_pos_of_neg_of_neg h hn)
  · have hs : 0 ≤ (∑ u ∈ univ.filter (G.Adj i), (f i-f u)) := by
      apply Finset.sum_nonneg
      intro u _
      have h := (abs_le.mp (best u (mem_univ _))).2
      rw [abs_of_pos hp] at h
      exact sub_nonneg.mpr h
    rw [he i] at hs
    by_contra! h
    exact (not_lt_of_ge hs) (mul_neg_of_neg_of_pos h hp)

/-- For pilot 199 every Laplacian eigenvalue already violates the claimed bound. -/
theorem algebraic_connectivity_bound_false (gamma : ℕ)
    (hg : IsLeast {k : ℕ | ∃ S : Finset (V 5), Dominates (corona 5) S ∧ S.card=k} gamma)
    (ρ σ : ℝ) (hρ : IsGreatest {lam : ℝ | AdjEigen (corona 5) lam} ρ)
    (hσ : LaplEigen (corona 5) σ) :
    ρ < min (gamma : ℝ) (σ+((corona 5).cliqueFinset 3).card) := by
  have hs := lapl_eigen_nonneg hσ
  rw [hg.unique (gamma_exact 5), hρ.unique spectral_five_exact, triangle_count_five]
  have sr0 := Real.sqrt_nonneg 5
  have sr2 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have he : Real.sqrt 5 < (5/2:ℝ) := by nlinarith
  exact lt_min (by norm_num; linarith) (by norm_num; linarith)

end CoronaSurvivors
#print axioms CoronaSurvivors.algebraic_connectivity_bound_false
