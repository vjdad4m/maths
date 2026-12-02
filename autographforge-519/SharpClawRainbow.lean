import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! Normalized AutoGraphForge 519: the proposed additive bound is false for the
implemented singleton rainbow invariant. A sharp multiplicative replacement
follows by coloring a largest independent set of Roman-zero vertices. -/
namespace SharpClawRainbow
open Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Roman (f : V → ℕ) : Prop :=
  (∀ x, f x ≤ 2) ∧ ∀ x, f x=0 → ∃ y, G.Adj x y ∧ f y=2

def Rainbow {k : ℕ} (r : V → Option (Fin k)) : Prop :=
  ∀ x, r x=none → ∀ i, ∃ y, G.Adj x y ∧ r y=some i

def weight {k : ℕ} (r : V → Option (Fin k)) := (univ.filter fun x => r x≠none).card

noncomputable def rainbowNumber (k : ℕ) :=
  sInf {n | ∃ r : V → Option (Fin k), Rainbow G r ∧ weight r=n}
noncomputable def romanNumber :=
  sInf {n | ∃ f : V → ℕ, Roman G f ∧ (∑ x, f x)=n}

def Indep {W : Type*} (H : SimpleGraph W) (S : Finset W) := ∀ x∈S, ∀ y∈S, ¬H.Adj x y
def LocalIndep {W : Type*} (H : SimpleGraph W) (d : ℕ) :=
  ∀ x (S : Finset W), (∀ y∈S, H.Adj x y) → Indep H S → S.card≤d
def ClawFree {W : Type*} (H : SimpleGraph W) :=
  ∀ x a b c, H.Adj x a → H.Adj x b → H.Adj x c → a≠b → a≠c → b≠c →
    H.Adj a b ∨ H.Adj a c ∨ H.Adj b c

omit [Fintype V] [DecidableRel G.Adj] in
theorem claw_iff : ClawFree G ↔ LocalIndep G 2 := by
  classical
  constructor
  · intro hc x S hs hi
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp h
    rcases hc x a b c (hs a ha) (hs b hb) (hs c hc') hab hac hbc with ab|ac|bc
    · exact hi _ ha _ hb ab
    · exact hi _ ha _ hc' ac
    · exact hi _ hb _ hc' bc
  · intro h x a b c ha hb hc hab hac hbc
    by_contra! bad
    let S : Finset V := {a,b,c}
    have hs (y : V) (hy : y∈S) : G.Adj x y := by
      rcases (by simpa [S] using hy : y=a ∨ y=b ∨ y=c) with rfl|rfl|rfl <;> assumption
    have hi : Indep G S := by
      intro y hy z hz
      have hy' : y=a ∨ y=b ∨ y=c := by simpa [S] using hy
      have hz' : z=a ∨ z=b ∨ z=c := by simpa [S] using hz
      rcases hy' with rfl|rfl|rfl <;> rcases hz' with rfl|rfl|rfl <;> first | exact G.loopless.irrefl _ | grind [SimpleGraph.adj_comm]
    have := h x S hs hi
    simp [S,hab,hac,hbc] at this

theorem sharp_bound {d : ℕ} (hd : 1≤d) (hl : LocalIndep G d) :
    2*rainbowNumber G 2 ≤ (d+1)*romanNumber G := by
  classical
  let top (_ : V) := 1
  obtain ⟨f,hf,hw⟩ := Nat.sInf_mem (s:={n | ∃ f : V → ℕ, Roman G f ∧ (∑ x, f x)=n})
    ⟨_,top,by simp [Roman,top],rfl⟩
  let L (n : ℕ) := univ.filter fun x => f x=n
  let candidates := (L 0).powerset.filter (Indep G)
  have he : ∅∈candidates := by simp [candidates,Indep]
  obtain ⟨S,hs,hbest⟩ := exists_max_image candidates Finset.card ⟨∅,he⟩
  obtain ⟨hs0,hsI⟩ := mem_filter.mp hs
  have hz := mem_powerset.mp hs0
  have dom (x : V) (hx : x∈L 0) (hn : x∉S) : ∃ y∈S, G.Adj x y := by
    by_contra! h
    have hi : Indep G (insert x S) := by
      intro a ha b hb
      by_cases ea : a=x
      · subst a; rcases mem_insert.mp hb with eq|hb
        · subst b; exact G.loopless.irrefl _
        · exact h b hb
      · have haS := (mem_insert.mp ha).resolve_left ea
        rcases mem_insert.mp hb with eq|hb
        · subst b; exact fun he => h a haS he.symm
        · exact hsI a haS b hb
    have hb := hbest (insert x S) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hz),hi⟩)
    rw [card_insert_of_notMem hn] at hb; omega
  let own (v : V) := if h : f v=0 then (hf.2 v h).choose else v
  have prop (v : V) (h : f v=0) : G.Adj v (own v) ∧ f (own v)=2 := by
    simpa [own,h] using (hf.2 v h).choose_spec
  have load (x : V) : (S.filter fun z => own z=x).card≤d := by
    apply hl x
    · intro z hh; obtain ⟨hzS,eq⟩ := mem_filter.mp hh
      simpa only [eq] using (prop z (mem_filter.mp (hz hzS)).2).1.symm
    · intro a ha b hb; exact hsI _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
  have size : S.card ≤ d*(L 2).card := by
    have H := sum_card_fiberwise_eq_card_filter S (L 2) own
    rw [filter_true_of_mem (by intro z h; exact mem_filter.mpr ⟨mem_univ _,(prop z (mem_filter.mp (hz h)).2).2⟩)] at H
    rw [← H]
    calc _ ≤ ∑ _x ∈ L 2, d := sum_le_sum fun x _ => load x
         _ = _ := by simp [Nat.mul_comm]
  let r (v : V) : Option (Fin 2) := if v∈S then some 1 else if f v=0 then none else some 0
  have hr : Rainbow G r := by
    intro x hh i
    have hx : f x=0 ∧ x∉S := by
      by_cases h : x∈S <;> by_cases e : f x=0 <;> simp_all [r]
    fin_cases i
    · obtain ⟨y,hy,hy2⟩ := hf.2 x hx.1
      have hn : y∉S := fun hh => by have h0 := (mem_filter.mp (hz hh)).2; omega
      exact ⟨y,hy,by simp [r,hn,hy2]⟩
    · obtain ⟨y,hy,hadj⟩ := dom x (mem_filter.mpr ⟨mem_univ _,hx.1⟩) hx.2
      exact ⟨y,hadj,by simp [r,hy]⟩
  have low : rainbowNumber G 2 ≤ weight r := Nat.sInf_le (s:={n | ∃ r : V → Option (Fin 2),
    Rainbow G r ∧ weight r=n}) ⟨r,hr,rfl⟩
  have sub : (univ.filter fun x => r x≠none) ⊆ S ∪ (L 1 ∪ L 2) := by
    intro x hx
    by_cases h : x∈S
    · exact mem_union_left _ h
    · have hpos : f x≠0 := by intro hf0; simpa [r,h,hf0] using (mem_filter.mp hx).2
      have H := hf.1 x
      have H' : f x=1 ∨ f x=2 := by omega
      simpa [h,L] using H'
  have cost : weight r ≤ S.card+((L 1).card+(L 2).card) :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  have layer (n : ℕ) : (L n).card = ∑ x, if f x=n then 1 else 0 := by simp [L]
  have wt : (∑ x, f x) = (L 1).card+2*(L 2).card := by
    rw [layer,layer,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro x _
    have h := hf.1 x
    have choices : f x=0 ∨ f x=1 ∨ f x=2 := by omega
    rcases choices with h0|h1|h2 <;> simp_all
  change (∑ x, f x) = romanNumber G at hw
  rw [←hw,wt]
  have hh := Nat.mul_le_mul_right (L 1).card hd
  nlinarith
theorem claw_bound (hc : ClawFree G) : 2*rainbowNumber G 2 ≤ 3*romanNumber G :=
  sharp_bound G (by decide : 1≤2) ((claw_iff G).mp hc)
/-- Two triangles share vertex 0; peripheral vertex 1 is the port. -/
def loc (x y : Fin 5) : Prop := x≠y ∧ (x=0 ∨ y=0 ∨ (x.val≤2 ↔ y.val≤2))
instance (x y : Fin 5) : Decidable (loc x y) := inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))
def block (t : ℕ) : SimpleGraph (Fin (t+1) × Fin 5) where
  Adj x y := (x.1=y.1 ∧ loc x.2 y.2) ∨ (x.1≠y.1 ∧ x.2=1 ∧ y.2=1)
  symm := ⟨by unfold loc; grind⟩
  loopless := ⟨by simp [loc]⟩
instance {t : ℕ} : DecidableRel (block t).Adj := fun x y =>
  inferInstanceAs (Decidable ((_ ∧ loc x.2 y.2) ∨ (_ ∧ _ ∧ _)))


set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192
private theorem localClaw : ∀ x a b c, loc x a → loc x b → loc x c →
    a≠b → a≠c → b≠c → loc a b ∨ loc a c ∨ loc b c := by decide
private theorem portClique : ∀ a b, loc 1 a → loc 1 b → a≠b → loc a b := by decide
theorem block_clawfree (t : ℕ) : ClawFree (block t) := by
  rintro ⟨x,u⟩ ⟨a,v⟩ ⟨b,w⟩ ⟨c,z⟩ ha hb hc hab hac hbc
  change (_=a ∧ loc u v) ∨ (_≠a ∧ u=1 ∧ v=1) at ha
  change (_=b ∧ loc u w) ∨ (_≠b ∧ u=1 ∧ w=1) at hb
  change (_=c ∧ loc u z) ∨ (_≠c ∧ u=1 ∧ z=1) at hc
  change ((_ ∧ loc v w) ∨ (_ ∧ _ ∧ _)) ∨ ((_ ∧ loc v z) ∨ (_ ∧ _ ∧ _)) ∨ ((_ ∧ loc w z) ∨ (_ ∧ _ ∧ _))
  simp only [ne_eq,Prod.mk.injEq,not_and] at hab hac hbc
  rcases ha with ⟨ha,hv⟩|⟨ha,hu,hv⟩ <;> rcases hb with ⟨hb,hw⟩|⟨hb,hu',hw⟩ <;>
    rcases hc with ⟨hc,hz⟩|⟨hc,hu'',hz⟩
  · have := localClaw u v w z hv hw hz (hab (ha.symm.trans hb)) (hac (ha.symm.trans hc)) (hbc (hb.symm.trans hc))
    grind
  all_goals grind only [portClique]

theorem block_connected (t : ℕ) : (block t).Connected := by
  have within (i : Fin (t+1)) (v : Fin 5) : (block t).Reachable (i,v) (i,0) := by
    by_cases h : v=0
    · subst v; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl,h,Or.inr (Or.inl rfl)⟩ : (block t).Adj (i,v) (i,0))
  constructor
  rintro ⟨i,u⟩ ⟨j,v⟩
  have a := (within i u).trans (within i 1).symm
  have b := (within j 1).trans (within j v).symm
  by_cases h : i=j
  · subst j; exact a.trans b
  · exact a.trans ((SimpleGraph.Adj.reachable (Or.inr ⟨h,rfl,rfl⟩ : (block t).Adj (i,1) (j,1))).trans b)

/-- Even if the port has arbitrary external help, at least three locally
colored vertices are needed to two-dominate all four non-port vertices. -/

private theorem localCost : ∀ S : Finset (Fin 5),
    (∀ x, x≠1 → x∉S → ∃ a∈S, ∃ b∈S, a≠b ∧ loc x a ∧ loc x b) → 3≤S.card := by decide

private theorem rainbow_cost (t : ℕ) (r : Fin (t+1) × Fin 5 → Option (Fin 2))
    (hr : Rainbow (block t) r) : 3*(t+1)≤weight r := by
  let S (i : Fin (t+1)) := univ.filter fun x : Fin 5 => r (i,x)≠none
  have lb (i) : 3≤(S i).card := by
    apply localCost
    intro x hport hout
    have hrx : r (i,x)=none := by by_contra h; exact hout (mem_filter.mpr ⟨mem_univ _,h⟩)
    have get (c : Fin 2) : ∃ z, z∈S i ∧ r (i,z)=some c ∧ loc x z := by
      obtain ⟨⟨j,z⟩,hj,hc⟩ := hr _ hrx c
      rcases hj with ⟨eq,hz⟩|⟨_,bad,_⟩
      · change i=j at eq; subst j
        exact ⟨z,mem_filter.mpr ⟨mem_univ _,by simp [hc]⟩,hc,hz⟩
      · exact False.elim (hport bad)
    obtain ⟨a,ha,ca,la⟩ := get 0
    obtain ⟨b,hb,cb,lb⟩ := get 1
    refine ⟨a,ha,b,hb,?_,la,lb⟩
    rintro rfl; rw [ca] at cb; contradiction
  have E : weight r = ∑ i, (S i).card := by
    have e : weight r = ∑ p, if r p≠none then 1 else 0 := by simp only [weight,sum_boole,Nat.cast_id]
    rw [e,Fintype.sum_prod_type]; simp only [S,sum_boole,Nat.cast_id]
  rw [E]
  calc _ = ∑ _i : Fin (t+1), 3 := by simp [Nat.mul_comm]
       _ ≤ _ := sum_le_sum fun i _ => lb i

theorem block_exact (t : ℕ) : (block t).Connected ∧ ClawFree (block t) ∧
    rainbowNumber (block t) 2=3*(t+1) ∧ romanNumber (block t)=2*(t+1) := by
  let f (x : Fin (t+1) × Fin 5) := if x.2=0 then 2 else 0
  have hf : Roman (block t) f := by
    constructor
    · intro x; simp [f]; split <;> decide
    · rintro ⟨i,x⟩ hx
      have hn : x≠0 := by intro h; simp [f,h] at hx
      exact ⟨(i,0),Or.inl ⟨rfl,hn,Or.inr (Or.inl rfl)⟩,by simp [f]⟩
  have ru : romanNumber (block t) ≤ 2*(t+1) := by
    apply Nat.sInf_le (s:={n | ∃ f : Fin (t+1) × Fin 5 → ℕ, Roman (block t) f ∧ (∑ x, f x)=n})
    exact ⟨f,hf,by simp [f,Fintype.sum_prod_type,Nat.mul_comm]⟩
  have triv : Rainbow (block t) (fun _ => some (0 : Fin 2)) := by simp [Rainbow]
  obtain ⟨r,hr,hw⟩ := Nat.sInf_mem (s:={n | ∃ r : Fin (t+1) × Fin 5 → Option (Fin 2),
    Rainbow (block t) r ∧ weight r=n}) ⟨_,_,triv,rfl⟩
  change weight r=rainbowNumber (block t) 2 at hw
  have rl := rainbow_cost t r hr
  have g := claw_bound (block t) (block_clawfree t)
  exact ⟨block_connected t,block_clawfree t,by omega,by omega⟩

theorem normalized_519_false : ¬ rainbowNumber (block 1) 2 ≤ romanNumber (block 1)+1 := by
  obtain ⟨_,_,a,b⟩ := block_exact 1; rw [a,b]; decide

#print axioms sharp_bound
#print axioms claw_bound
#print axioms block_exact
#print axioms normalized_519_false
end SharpClawRainbow
