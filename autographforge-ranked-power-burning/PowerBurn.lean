import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! AutoGraphForge ranked audit entries 54 and 55: the power-domination
number is unbounded on connected simple graphs of burning number at most 3. -/
namespace PowerBurn
open Finset
abbrev V (m : ℕ) := Option (Fin m × Option Bool)
def root (m : ℕ) : V m := none
def arm {m : ℕ} (i : Fin m) : V m := some (i,none)
def leaf {m : ℕ} (i : Fin m) (b : Bool) : V m := some (i,some b)

def adjacent {m : ℕ} : V m → V m → Prop
  | none, some (_,none) => True
  | some (_,none), none => True
  | some (i,none), some (j,some _) => i=j
  | some (i,some _), some (j,none) => i=j
  | _, _ => False

instance {m : ℕ} : DecidableRel (@adjacent m) := fun x y => by
  rcases x with _|⟨i,_|b⟩ <;> rcases y with _|⟨j,_|d⟩ <;>
    unfold adjacent <;> infer_instance

def G (m : ℕ) : SimpleGraph (V m) where
  Adj := adjacent
  symm := ⟨fun x y h => by
    rcases x with _|⟨i,_|b⟩ <;> rcases y with _|⟨j,_|d⟩ <;>
      simp only [adjacent] at * <;> grind⟩
  loopless := ⟨fun x => by rcases x with _|⟨i,_|b⟩ <;> simp [adjacent]⟩

instance {m : ℕ} : DecidableRel (G m).Adj := inferInstanceAs (DecidableRel (@adjacent m))

private theorem leaf_neighbor {m : ℕ} {u : V m} {i : Fin m} {b : Bool}
    (hu : (G m).Adj u (leaf i b)) : u = arm i := by
  rcases u with _|⟨j,_|c⟩ <;> simp_all [G, adjacent, leaf, arm]

/-- Standard power-domination process: the closed neighborhood of S is initially
observed; a monitored vertex can subsequently force its unique unmonitored neighbor.
We take all currently possible forces together in each round. -/
def Observed {α : Type*} [DecidableEq α] (H : SimpleGraph α) (S : Finset α) : ℕ → α → Prop
  | 0,v => v ∈ S ∨ ∃ u ∈ S, H.Adj u v
  | t+1,v => Observed H S t v ∨ ∃ u, Observed H S t u ∧ H.Adj u v ∧
        ∀ w, H.Adj u w → ¬Observed H S t w → w=v

def PowerDominates {α : Type*} [DecidableEq α] (H : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ v, ∃ t, Observed H S t v

/-- Two private leaves form a fort: if a seed misses their closed neighborhood
then neither leaf can ever be the first forced one. -/
theorem twin_fort {m : ℕ} (i : Fin m) (S : Finset (V m))
    (ha : arm i ∉ S) (hl : ∀ b, leaf i b ∉ S) :
    ∀ t b, ¬ Observed (G m) S t (leaf i b) := by
  intro t
  induction t with
  | zero =>
    intro b h
    rcases h with h | ⟨u,hu,hadj⟩
    · exact hl b h
    · exact ha ((leaf_neighbor hadj) ▸ hu)
  | succ t ih =>
    intro b h
    rcases h with h | ⟨u,_,hadj,unique⟩
    · exact ih b h
    · have he := leaf_neighbor hadj
      subst u
      have hh := unique (leaf i (!b)) (show (G m).Adj (arm i) (leaf i (!b)) from rfl) (ih (!b))
      cases b <;> simp [leaf] at hh

def owner {m : ℕ} (v : V m) : Option (Fin m) := v.map Prod.fst

theorem power_lower {m : ℕ} {S : Finset (V m)} (hs : PowerDominates (G m) S) : m ≤ S.card := by
  have hits (i : Fin m) : ∃ v : S, owner v.val = some i := by
    by_contra! h
    have ha : arm i ∉ S := fun ha => h ⟨arm i, ha⟩ rfl
    have hl (b : Bool) : leaf i b ∉ S := fun hb => h ⟨leaf i b, hb⟩ rfl
    obtain ⟨t,ht⟩ := hs (leaf i true)
    exact twin_fort i S ha hl t true ht
  choose f hf using hits
  have hinj : Function.Injective f := by
    intro i j he
    exact Option.some.inj ((hf i).symm.trans (he ▸ hf j))
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f hinj

def allArms (m : ℕ) : Finset (V m) := univ.image arm

theorem arms_card (m : ℕ) : (allArms m).card = m := by
  have h : Function.Injective (@arm m) := by intro i j he; simpa [arm] using he
  simp [allArms, Finset.card_image_of_injective _ h]

theorem arms_power (m : ℕ) [NeZero m] : PowerDominates (G m) (allArms m) := by
  have ha (i : Fin m) : arm i ∈ allArms m := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  intro v
  refine ⟨0,?_⟩
  rcases v with _|⟨i,_|b⟩
  · exact Or.inr ⟨arm 0,ha 0,True.intro⟩
  · exact Or.inl (ha i)
  · exact Or.inr ⟨_,ha i,rfl⟩

noncomputable def powerNumber (m : ℕ) : ℕ :=
  sInf {s | ∃ S : Finset (V m), S.card=s ∧ PowerDominates (G m) S}

theorem power_eq (m : ℕ) [NeZero m] : powerNumber m = m := by
  let A : Set ℕ := {s | ∃ S : Finset (V m), S.card=s ∧ PowerDominates (G m) S}
  have hm : m ∈ A := ⟨allArms m, arms_card m, arms_power m⟩
  have hmin := Nat.sInf_mem (s:=A) ⟨m,hm⟩
  obtain ⟨S,hS,hs⟩ := hmin
  change sInf A = m
  exact le_antisymm (Nat.sInf_le hm) (hS ▸ power_lower hs)

private theorem root_walk (m : ℕ) (v : V m) :
    ∃ p : (G m).Walk v (root m), p.length ≤ 2 := by
  rcases v with _|⟨i,_|b⟩
  · exact ⟨.nil,by change 0 ≤ 2; decide⟩
  · exact ⟨.cons (show (G m).Adj (arm i) (root m) from True.intro) .nil,by change 1 ≤ 2; decide⟩
  · exact ⟨.cons (show (G m).Adj (leaf i b) (arm i) from rfl)
        (.cons (show (G m).Adj (arm i) (root m) from True.intro) .nil),by change 2 ≤ 2; decide⟩

theorem connected (m : ℕ) : (G m).Connected := by
  constructor
  intro u v
  obtain ⟨hu,_⟩ := root_walk m u
  obtain ⟨hv,_⟩ := root_walk m v
  exact hu.reachable.trans hv.reachable.symm

def BurnsIn {α : Type*} (H : SimpleGraph α) (b : ℕ) : Prop :=
  ∃ source : Fin b → α, ∀ v, ∃ i : Fin b, H.dist v (source i) ≤ b-1-i.val

noncomputable def burningNumber (m : ℕ) : ℕ := sInf {b | BurnsIn (G m) b}

theorem burns_three (m : ℕ) : burningNumber m ≤ 3 := by
  apply Nat.sInf_le (s:={b | BurnsIn (G m) b})
  refine ⟨fun _ => root m,?_⟩
  intro v
  obtain ⟨p,hp⟩ := root_walk m v
  exact ⟨0,(SimpleGraph.dist_le p).trans hp⟩

/-- One finite connected witness with power number exactly 5 versus a burning
number at most 3, disproving both equivalent source displays. -/
theorem ranked_counterexample :
    (G 5).Connected ∧ 1 < Fintype.card (V 5) ∧ powerNumber 5 = 5 ∧
    ¬ ((powerNumber 5 : ℤ) ≤ 3*(burningNumber 5 : ℤ)-5) ∧
    ¬ ((1/3 : ℚ)*powerNumber 5 + 5/3 ≤ (burningNumber 5 : ℚ)) := by
  refine ⟨connected _,by decide, power_eq _,?_,?_⟩
  · rw [power_eq]; have := burns_three 5; omega
  · rw [power_eq]
    have hb : (burningNumber 5 : ℚ) ≤ 3 := by exact_mod_cast burns_three 5
    norm_num
    linarith

#print axioms ranked_counterexample
#print axioms power_eq
#print axioms burns_three
end PowerBurn

namespace PowerBurn
open Finset SimpleGraph

/-- A graph that can burn in at most two rounds has a single power-domination
seed: the first fire sees all vertices except possibly the last ignition. -/
theorem one_power_seed_of_burns_at_most_two {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hc : H.Connected) {b : ℕ} (h : BurnsIn H b) (hb : b ≤ 2) :
    ∃ r : V, PowerDominates H {r} := by
  obtain ⟨src,cover⟩ := h
  have bcases : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases bcases with rfl|rfl|rfl
  · obtain ⟨v⟩ := hc.nonempty
    obtain ⟨i,_⟩ := cover v
    exact Fin.elim0 i
  · refine ⟨src 0,?_⟩
    intro v
    obtain ⟨i,hi⟩ := cover v
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    have e : v=src 0 := hc.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hi)
    exact ⟨0,Or.inl (mem_singleton.mpr e)⟩
  · let r := src 0
    let s := src 1
    have focus (v : V) (hn : ¬Observed H {r} 0 v) : v=s := by
      obtain ⟨i,hi⟩ := cover v
      fin_cases i
      · change H.dist v r ≤ 1 at hi
        have hd : H.dist v r = 0 ∨ H.dist v r = 1 := by omega
        rcases hd with hz|ho
        · exact (hn (Or.inl (mem_singleton.mpr (hc.dist_eq_zero_iff.mp hz)))).elim
        · exact (hn (Or.inr ⟨r,mem_singleton_self _,(H.dist_eq_one_iff_adj.mp ho).symm⟩)).elim
      · change H.dist v s ≤ 0 at hi
        exact hc.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hi)
    refine ⟨r,?_⟩
    intro v
    by_cases hobs : Observed H {r} 0 v
    · exact ⟨0,hobs⟩
    · have hvr : v ≠ r := fun e => hobs (Or.inl (mem_singleton.mpr e))
      let _ : Nontrivial V := ⟨⟨v,r,hvr⟩⟩
      obtain ⟨w,hw⟩ := hc.preconnected.exists_adj_of_nontrivial v
      have e := focus v hobs
      have hwo : Observed H {r} 0 w := by
        by_contra hn
        exact hw.ne ((focus w hn).trans e.symm |>.symm)
      refine ⟨1,Or.inr ⟨w,hwo,hw.symm,?_⟩⟩
      intro u _ hn
      exact (focus u hn).trans e.symm

#print axioms one_power_seed_of_burns_at_most_two
end PowerBurn

namespace PowerBurn
open Finset SimpleGraph

/-- On the twin-leaf family with at least two arms the burning number is
exactly three, not just at most three. -/
theorem burning_exactly_three (m : ℕ) (hm : 2 ≤ m) : burningNumber m = 3 := by
  apply le_antisymm (burns_three m)
  by_contra! h
  have attainable : BurnsIn (G m) (burningNumber m) := by
    apply Nat.sInf_mem (s:={n | BurnsIn (G m) n})
    let e := Fintype.equivFin (V m)
    refine ⟨_,e.symm,?_⟩
    intro v
    exact ⟨e v,by rw [e.symm_apply_apply,SimpleGraph.dist_self]; omega⟩
  obtain ⟨r, hr⟩ := one_power_seed_of_burns_at_most_two (connected m) attainable (by omega)
  have hc := power_lower hr
  simp at hc
  omega

#print axioms burning_exactly_three
end PowerBurn
