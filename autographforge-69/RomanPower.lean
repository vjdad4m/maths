import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-! A starting seed set can be completed to a power dominating set at a cost
of at most one extra seed per two initially unobserved vertices. -/
namespace RomanPower
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def ClosedNbr (S : Finset V) : Finset V :=
  univ.filter (fun v => v∈S ∨ ∃ u∈S, G.Adj u v)

def Stable (X : Finset V) : Prop :=
  ∀ u ∈ X, ((G.neighborFinset u) \ X).card ≤ 1 → G.neighborFinset u ⊆ X

noncomputable def Hull (S : Finset V) : Finset V :=
  univ.filter (fun v => ∀ X : Finset V, ClosedNbr G S ⊆ X → Stable G X → v∈X)

def PowerDominates (S : Finset V) : Prop := Hull G S = univ

private theorem seed_in_closed {S : Finset V} {v : V} (h : v∈S) :
    v∈ClosedNbr G S := mem_filter.mpr ⟨mem_univ _,Or.inl h⟩

private theorem adj_in_closed {S : Finset V} {u v : V} (h : u∈S) (ha : G.Adj u v) :
    v∈ClosedNbr G S := mem_filter.mpr ⟨mem_univ _,Or.inr ⟨u,h,ha⟩⟩

private theorem closed_mono {S T : Finset V} (h : S⊆T) : ClosedNbr G S ⊆ ClosedNbr G T := by
  intro v hv
  rcases (mem_filter.mp hv).2 with hS | ⟨u,hu,ha⟩
  · exact seed_in_closed G (h hS)
  · exact adj_in_closed G (h hu) ha

private theorem hull_contains_closed (S : Finset V) : ClosedNbr G S ⊆ Hull G S := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,fun _ hx _ => hx hv⟩

private theorem hull_mono {S T : Finset V} (h : S⊆T) : Hull G S ⊆ Hull G T := by
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,fun X hx hs => ?_⟩
  exact (mem_filter.mp hv).2 X ((closed_mono G h).trans hx) hs

private theorem hull_stable (S : Finset V) : Stable G (Hull G S) := by
  intro u hu hU v hv
  refine mem_filter.mpr ⟨mem_univ _,fun X hc hs => ?_⟩
  have sub : Hull G S ⊆ X := fun v h => (mem_filter.mp h).2 X hc hs
  have hsub : G.neighborFinset u \ X ⊆ G.neighborFinset u \ Hull G S := by
    intro w hw
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨hw,fun hh => hn (sub hh)⟩
  exact hs u (sub hu) ((card_le_card hsub).trans hU) hv

private theorem outside_pair (X : Finset V) (S : Finset V) (hX : X=Hull G S)
    (hi : ∀ v, ∃ w, G.Adj v w) (hnot : X≠univ) :
    ∃ r a b : V, a≠b ∧ a∉X ∧ b∉X ∧
      a∈ClosedNbr G (insert r S) ∧ b∈ClosedNbr G (insert r S) := by
  classical
  obtain ⟨v,hv⟩ : ∃ v, v∉X := by
    by_contra! h
    exact hnot (eq_univ_of_forall h)
  obtain ⟨w,ha⟩ := hi v
  by_cases hw : w∈X
  · have hmany : 1 < (G.neighborFinset w \ X).card := by
      by_contra! hle
      have hst : Stable G X := hX ▸ hull_stable G S
      have hnb : v∈G.neighborFinset w := (G.mem_neighborFinset w v).mpr ha.symm
      exact hv (hst w hw hle hnb)
    obtain ⟨a,ha',b,hb',hne⟩ := Finset.one_lt_card.mp hmany
    have hu : w∈insert w S := mem_insert_self _ _
    obtain ⟨hna,haX⟩ := mem_sdiff.mp ha'
    obtain ⟨hnb,hbX⟩ := mem_sdiff.mp hb'
    exact ⟨w,a,b,hne,haX,hbX,
      adj_in_closed G hu ((G.mem_neighborFinset w a).mp hna),
      adj_in_closed G hu ((G.mem_neighborFinset w b).mp hnb)⟩
  · have hu : v∈insert v S := mem_insert_self _ _
    exact ⟨v,v,w,ha.ne,hv,hw,seed_in_closed G hu,adj_in_closed G hu ha⟩

/-- A seed can add at least two previously unobserved vertices unless the
whole graph is already observed. Keeping a stable hull means all free forces
have already been applied before paying for another seed. -/
theorem grow_hull (S : Finset V) (hi : ∀ v, ∃ w, G.Adj v w)
    (hn : Hull G S ≠ univ) :
    ∃ r : V, (Hull G S).card+2 ≤ (Hull G (insert r S)).card := by
  obtain ⟨r,a,b,hab,ha,hb,hac,hbc⟩ := outside_pair G (Hull G S) S rfl hi hn
  refine ⟨r,?_⟩
  have ha' := hull_contains_closed G (insert r S) hac
  have hb' := hull_contains_closed G (insert r S) hbc
  have hsub : insert a (insert b (Hull G S)) ⊆ Hull G (insert r S) := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact ha'
    rcases mem_insert.mp hv with rfl|hv
    · exact hb'
    · exact hull_mono G (subset_insert _ _) hv
  have hc := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hab,ha]),card_insert_of_notMem hb] at hc
  omega

noncomputable def remaining (S : Finset V) : ℕ := Fintype.card V-(Hull G S).card

/-- Stronger than the Roman comparison: the exact budget charges one unit
for each initially unobserved vertex and two for each seed. -/
theorem extend_seeds (S : Finset V) (hi : ∀ v, ∃ w, G.Adj v w) :
    ∃ T : Finset V, S⊆T ∧ PowerDominates G T ∧
      2*T.card ≤ 2*S.card+remaining G S := by
  classical
  let choices := (univ : Finset (Finset V)).filter
    (fun T => S⊆T ∧ 2*T.card+remaining G T ≤ 2*S.card+remaining G S)
  have hc : choices.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,Subset.rfl,le_rfl⟩⟩
  obtain ⟨T,ht,hm⟩ := Finset.exists_max_image choices (fun T => (Hull G T).card) hc
  obtain ⟨hST,hbudget⟩ := (mem_filter.mp ht).2
  refine ⟨T,hST,?_,by omega⟩
  unfold PowerDominates
  by_contra hn
  obtain ⟨r,hgrow⟩ := grow_hull G T hi hn
  let U := insert r T
  have hUcard : U.card ≤ T.card+1 := card_insert_le ..
  have hremain : remaining G U+2 ≤ remaining G T := by
    have hcard : (Hull G U).card ≤ Fintype.card V := card_le_univ _
    change (Hull G T).card+2 ≤ (Hull G U).card at hgrow
    unfold remaining
    omega
  have hU : U∈choices := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,hST.trans (subset_insert _ _),?_⟩
    omega
  have h := hm U hU
  change (Hull G U).card ≤ (Hull G T).card at h
  change (Hull G T).card+2 ≤ (Hull G U).card at hgrow
  omega

#print axioms extend_seeds
end RomanPower

namespace RomanPower
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Roman (f : V → ℕ) : Prop :=
  (∀ v, f v≤2) ∧ ∀ v, f v=0 → ∃ u, G.Adj u v ∧ f u=2

noncomputable def romanNumber : ℕ :=
  sInf {n | ∃ f : V → ℕ, (∑ v, f v)=n ∧ Roman G f}

noncomputable def powerNumber : ℕ :=
  sInf {n | ∃ S : Finset V, S.card=n ∧ PowerDominates G S}

/-- Each Roman labeling yields a power seed set of at most half its weight. -/
theorem seed_weight (hi : ∀ v, ∃ w, G.Adj v w) {f : V → ℕ} (hf : Roman G f) :
    ∃ T : Finset V, PowerDominates G T ∧ 2*T.card ≤ ∑ v, f v := by
  classical
  let S := (univ : Finset V).filter (fun v => f v=2)
  let A := (univ : Finset V).filter (fun v => f v=1)
  have hc : (univ \ Hull G S) ⊆ A := by
    intro v hv
    have hn := (mem_sdiff.mp hv).2
    have hne2 : f v≠2 := fun e => hn (hull_contains_closed G S
      (seed_in_closed G (mem_filter.mpr ⟨mem_univ _,e⟩)))
    have hne0 : f v≠0 := by
      intro e
      obtain ⟨u,ha,hfu⟩ := hf.2 v e
      exact hn (hull_contains_closed G S
        (adj_in_closed G (mem_filter.mpr ⟨mem_univ _,hfu⟩) ha))
    have h := hf.1 v
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have huge : remaining G S ≤ A.card := by
    have h := card_le_card hc
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at h
    exact h
  have w : (∑ v, f v) = 2*S.card+A.card := by
    have w0 (v : V) : f v = (if f v=2 then 2 else 0)+(if f v=1 then 1 else 0) := by
      have hh := hf.1 v
      split <;> split <;> omega
    have h2 : (∑ v : V, if f v=2 then (2:ℕ) else 0) = S.card*2 := by
      rw [← sum_filter]
      simp only [sum_const_nat,S]
    have h1 : (∑ v : V, if f v=1 then (1:ℕ) else 0) = A.card := by
      rw [← sum_filter]
      simp only [sum_const_nat,Nat.mul_one,A]
    rw [sum_congr rfl (fun v _ => w0 v),sum_add_distrib,h2,h1,Nat.mul_comm 2]
  obtain ⟨T,_,hT,hbudget⟩ := extend_seeds G S hi
  refine ⟨T,hT,?_⟩
  rw [w]
  omega

/-- Normalized AutoGraphForge row 69, strengthened to all graphs with no
isolated vertices. The integer comparison is equivalent to γP ≤ γR/2. -/
theorem twice_power_le_roman (hi : ∀ v, ∃ w, G.Adj v w) :
    2*powerNumber G ≤ romanNumber G := by
  let A : Set ℕ := {n | ∃ f : V → ℕ, (∑ v, f v)=n ∧ Roman G f}
  have hw : (∑ _v : V, (1:ℕ))∈A := by
    refine ⟨fun _ => 1,rfl,?_⟩
    exact ⟨fun _ => (show (1:ℕ)≤2 by decide),fun _ h => by change (1:ℕ)=0 at h; omega⟩
  obtain ⟨f,hf,hR⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change (∑ v, f v)=romanNumber G at hf
  obtain ⟨T,hT,hs⟩ := seed_weight G hi hR
  have hnum : powerNumber G≤T.card := Nat.sInf_le
    (s:={n | ∃ S : Finset V, S.card=n ∧ PowerDominates G S}) ⟨T,rfl,hT⟩
  omega

theorem normalized_69 [Nontrivial V] (hc : G.Connected) :
    2*powerNumber G ≤ romanNumber G :=
  twice_power_le_roman G hc.preconnected.exists_adj_of_nontrivial

#print axioms twice_power_le_roman
#print axioms normalized_69
end RomanPower
