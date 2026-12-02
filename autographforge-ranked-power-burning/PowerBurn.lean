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

namespace FixedParameters
open Finset SimpleGraph PowerBurn

abbrev V (m : ℕ) := Fin (2*m+1) ⊕ (Fin m × Option Bool)

def core {m : ℕ} (i : Fin (2*m+1)) : V m := .inl i
def root (m : ℕ) : V m := core 0
def arm {m : ℕ} (i : Fin m) : V m := .inr (i,none)
def leaf {m : ℕ} (i : Fin m) (b : Bool) : V m := .inr (i,some b)

def adjacent {m : ℕ} : V m → V m → Prop
  | .inl i,.inl j => i≠j
  | .inl i,.inr b => i=0 ∧ b.2=none
  | .inr b,.inl i => i=0 ∧ b.2=none
  | .inr a,.inr b => a.1=b.1 ∧ (a.2=none) ≠ (b.2=none)

instance {m : ℕ} : DecidableRel (@adjacent m) := fun x y => by
  cases x <;> cases y <;> unfold adjacent <;> infer_instance

def G (m : ℕ) : SimpleGraph (V m) where
  Adj := adjacent
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only [adjacent] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun x => by cases x <;> simp [adjacent]⟩

instance {m : ℕ} : DecidableRel (G m).Adj := inferInstanceAs (DecidableRel (@adjacent m))

private theorem leaf_neighbor {m : ℕ} {u : V m} {i : Fin m} {b : Bool}
    (hu : (G m).Adj u (leaf i b)) : u=arm i := by
  rcases u with j|⟨j,_|c⟩ <;> simp_all [G,adjacent,leaf,arm]

private theorem root_walk (m : ℕ) (u : V m) :
    ∃ p : (G m).Walk u (root m), p.length ≤ 2 := by
  rcases u with j|⟨i,_|b⟩
  · by_cases h : j=0
    · subst j; exact ⟨.nil,by change 0 ≤ 2; decide⟩
    · exact ⟨.cons (show (G m).Adj (core j) (root m) from h) .nil,by change 1 ≤ 2; decide⟩
  · exact ⟨.cons (show (G m).Adj (arm i) (root m) from ⟨rfl,rfl⟩) .nil,by change 1 ≤ 2; decide⟩
  · exact ⟨.cons (show (G m).Adj (leaf i b) (arm i) from ⟨rfl,by simp⟩)
        (.cons (show (G m).Adj (arm i) (root m) from ⟨rfl,rfl⟩) .nil),by change 2 ≤ 2; decide⟩

theorem connected (m : ℕ) : (G m).Connected := by
  constructor
  intro u v
  obtain ⟨p,_⟩ := root_walk m u
  obtain ⟨q,_⟩ := root_walk m v
  exact p.reachable.trans q.reachable.symm

private theorem twin_fort {m : ℕ} (i : Fin m) (S : Finset (V m))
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
      have hh := unique (leaf i (!b))
        (show (G m).Adj (arm i) (leaf i (!b)) from ⟨rfl,by simp⟩) (ih (!b))
      cases b <;> simp [leaf] at hh

private theorem clique_fort {m : ℕ} (hm : 0 < m) (S : Finset (V m))
    (hs : ∀ j, core j ∉ S) : ∀ t (i : Fin (2*m+1)), i≠0 → ¬ Observed (G m) S t (core i) := by
  intro t
  induction t with
  | zero =>
    intro i hi h
    rcases h with h | ⟨u,hu,hadj⟩
    · exact hs i h
    · cases u with
      | inl j => exact hs j hu
      | inr j => exact hi hadj.1
  | succ t ih =>
    intro i hi h
    rcases h with h | ⟨u,hu,hadj,unique⟩
    · exact ih i hi h
    · cases u with
      | inr j => exact hi hadj.1
      | inl j =>
        by_cases hj : j=0
        · subst j
          let one : Fin (2*m+1) := ⟨1,by omega⟩
          let two : Fin (2*m+1) := ⟨2,by omega⟩
          let other := if i=one then two else one
          have ot0 : other≠0 := by
            dsimp [other]
            split <;> intro he <;> have ee := congrArg Fin.val he <;> simp [one,two] at ee
          have oti : other≠i := by
            dsimp [other]
            split
            · rename_i h
              rw [h]
              intro e
              have ee := congrArg Fin.val e
              simp [one,two] at ee
            · rename_i h
              exact fun e => h e.symm
          have he := unique (core other) (show (G m).Adj (core 0) (core other) from ot0.symm) (ih other ot0)
          exact oti (Sum.inl.inj he)
        · exact ih j hj hu

def owner {m : ℕ} : V m → Option (Fin m)
  | .inl _ => none
  | .inr ij => some ij.1

theorem power_lower {m : ℕ} (hm : 0<m) {S : Finset (V m)}
    (hs : PowerDominates (G m) S) : m+1 ≤ S.card := by
  have hits (i : Fin m) : ∃ v : S, owner v.val = some i := by
    by_contra! h
    have ha : arm i ∉ S := fun ha => h ⟨arm i, ha⟩ rfl
    have hl (b : Bool) : leaf i b ∉ S := fun hb => h ⟨leaf i b,hb⟩ rfl
    obtain ⟨t,ht⟩ := hs (leaf i true)
    exact twin_fort i S ha hl t true ht
  have hc : ∃ j, core j ∈ S := by
    by_contra! h
    let i : Fin (2*m+1) := ⟨1,by omega⟩
    obtain ⟨t,ht⟩ := hs (core i)
    exact clique_fort hm S h t i (by intro e; have he := congrArg Fin.val e; simp [i] at he) ht
  choose f hf using hits
  obtain ⟨j,hj⟩ := hc
  let c : S := ⟨core j,hj⟩
  let map : Fin m ⊕ Unit → S := Sum.elim f (fun _ => c)
  have hinj : Function.Injective map := by
    intro x y he
    rcases x with x|x <;> rcases y with y|y
    · have hxy : f x = f y := he
      exact congrArg Sum.inl (Option.some.inj ((hf x).symm.trans (hxy ▸ hf y)))
    · have hh := (hf x).symm.trans (congrArg (fun z : S => owner z.val) he)
      have hh' : (some x : Option (Fin m)) = none := hh
      cases hh'
    · have hh := (hf y).symm.trans (congrArg (fun z : S => owner z.val) he.symm)
      have hh' : (some y : Option (Fin m)) = none := hh
      cases hh'
    · cases x; cases y; rfl
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,Fintype.card_coe] using
    Fintype.card_le_of_injective map hinj

def seeds (m : ℕ) : Finset (V m) := insert (root m) (univ.image arm)

theorem seeds_card (m : ℕ) : (seeds m).card=m+1 := by
  have hinj : Function.Injective (@arm m) := by
    intro i j h
    exact congrArg Prod.fst (Sum.inr.inj h)
  have hnot : root m ∉ (univ : Finset (Fin m)).image arm := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have e' : (Sum.inr (i,none) : V m) = Sum.inl 0 := e
    cases e'
  rw [seeds,card_insert_of_notMem hnot,card_image_of_injective _ hinj,card_univ,Fintype.card_fin]

theorem seeds_power (m : ℕ) : PowerDominates (G m) (seeds m) := by
  have hroot : root m ∈ seeds m := mem_insert_self _ _
  have har (i : Fin m) : arm i ∈ seeds m := mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  intro x
  refine ⟨0,?_⟩
  rcases x with j|⟨i,_|b⟩
  · by_cases h : j=0
    · subst j; exact Or.inl hroot
    · exact Or.inr ⟨root m,hroot,show (G m).Adj (root m) (core j) from Ne.symm h⟩
  · exact Or.inl (har i)
  · exact Or.inr ⟨arm i,har i,show (G m).Adj (arm i) (leaf i b) from ⟨rfl,by simp⟩⟩

noncomputable def powerNumber (m : ℕ) : ℕ :=
  sInf {s | ∃ S : Finset (V m), S.card=s ∧ PowerDominates (G m) S}

theorem power_exact (m : ℕ) (hm : 0<m) : powerNumber m = m+1 := by
  let A : Set ℕ := {s | ∃ S : Finset (V m), S.card=s ∧ PowerDominates (G m) S}
  have hw : m+1 ∈ A := ⟨seeds m,seeds_card m,seeds_power m⟩
  obtain ⟨S,hc,hs⟩ := Nat.sInf_mem (s:=A) ⟨m+1,hw⟩
  change sInf A = m+1
  exact le_antisymm (Nat.sInf_le hw) (hc ▸ power_lower hm hs)

noncomputable def burningNumber (m : ℕ) : ℕ := sInf {b | BurnsIn (G m) b}

theorem burning_exact (m : ℕ) (hm : 0<m) : burningNumber m = 3 := by
  have w : BurnsIn (G m) 3 := by
    refine ⟨fun _ => root m,?_⟩
    intro v
    obtain ⟨p,hp⟩ := root_walk m v
    exact ⟨0,(SimpleGraph.dist_le p).trans hp⟩
  have hu : burningNumber m ≤ 3 := Nat.sInf_le w
  apply le_antisymm hu
  by_contra! h
  have attainable : BurnsIn (G m) (burningNumber m) := Nat.sInf_mem (s:={n | BurnsIn (G m) n}) ⟨3,w⟩
  obtain ⟨r, hr⟩ := one_power_seed_of_burns_at_most_two (connected m) attainable (by omega)
  have hc := power_lower hm hr
  simp at hc
  omega

end FixedParameters

namespace FixedParameters
open Finset SimpleGraph

def SlaterWitness {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    [DecidableRel H.Adj] (S : Finset α) : Prop :=
  Fintype.card α ≤ S.card + ∑ v ∈ S, H.degree v

noncomputable def slaterNumber (m : ℕ) : ℕ :=
  sInf {s | ∃ S : Finset (V m), S.card=s ∧ SlaterWitness (G m) S}

private theorem anyCore_degree (m : ℕ) (u : Fin (2*m+1)) :
    2*m ≤ (G m).degree (core u) := by
  let f (i : Fin (2*m)) : (G m).neighborSet (core u) :=
    ⟨core (u.succAbove i), Fin.ne_succAbove u i⟩
  have inj : Function.Injective f := by
    intro i j h
    apply Fin.succAbove_right_injective (p:=u)
    exact Sum.inl.inj (congrArg Subtype.val h)
  simpa only [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree]
    using Fintype.card_le_of_injective f inj

private theorem root_degree (m : ℕ) : 3*m ≤ (G m).degree (root m) := by
  let f : Fin (2*m) ⊕ Fin m → (G m).neighborSet (root m) :=
    Sum.elim (fun i => ⟨core i.succ,show (0 : Fin (2*m+1)) ≠ i.succ from Ne.symm (Fin.succ_ne_zero _)⟩)
      (fun j => ⟨arm j,show (G m).Adj (root m) (arm j) from ⟨rfl,rfl⟩⟩)
  have inj : Function.Injective f := by
    intro x y he
    rcases x with x|x <;> rcases y with y|y
    · have h : x.succ=y.succ := Sum.inl.inj (congrArg Subtype.val he)
      exact congrArg Sum.inl (Fin.succ_injective _ h)
    · have h : core x.succ=arm y := congrArg Subtype.val he
      cases h
    · have h : arm x=core y.succ := congrArg Subtype.val he
      cases h
    · have h : (x,(none : Option Bool)) = (y,none) := Sum.inr.inj (congrArg Subtype.val he)
      exact congrArg Sum.inr (congrArg Prod.fst h)
  have q := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sum,Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree] at q
  omega

private theorem slater_witness (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (V m), S.card=2 ∧ SlaterWitness (G m) S := by
  let j : Fin (2*m+1) := ⟨1,by omega⟩
  have sep : root m ≠ core j := by
    intro e
    have ee := congrArg Fin.val (Sum.inl.inj e)
    simp [j] at ee
  refine ⟨{root m,core j},by simp [sep],?_⟩
  have hr := root_degree m
  have hj := anyCore_degree m j
  change Fintype.card (V m) ≤ ({root m,core j}:Finset (V m)).card +
    ∑ v ∈ ({root m,core j}:Finset (V m)), (G m).degree v
  simp [sep,V,Fintype.card_option]
  omega

private theorem absent_neighbor (m : ℕ) (hm : 0 < m) (u : V m) :
    ∃ v, u≠v ∧ ¬(G m).Adj u v := by
  let i : Fin m := ⟨0,hm⟩
  let one : Fin (2*m+1) := ⟨1,by omega⟩
  have h1 : one ≠ 0 := by intro e; have he := congrArg Fin.val e; simp [one] at he
  cases u with
  | inl j =>
    exact ⟨leaf i false,by simp [leaf],by simp [G,adjacent,leaf]⟩
  | inr j =>
    exact ⟨core one,by simp [core],fun h => h1 h.1⟩

private theorem degree_plus_one_lt (m : ℕ) (hm : 0 < m) (u : V m) :
    (G m).degree u+1 < Fintype.card (V m) := by
  obtain ⟨v,hv,hn⟩ := absent_neighbor m hm u
  let A : Finset (V m) := (univ : Finset (V m)).erase u
  have hsub : (G m).neighborFinset u ⊂ A := by
    apply ssubset_iff_subset_ne.mpr
    constructor
    · intro x hx
      rw [mem_neighborFinset] at hx
      exact mem_erase.mpr ⟨hx.ne.symm,mem_univ _⟩
    · intro he
      have hvA : v ∈ A := mem_erase.mpr ⟨hv.symm,mem_univ _⟩
      have hv' : v ∈ (G m).neighborFinset u := he.symm ▸ hvA
      rw [mem_neighborFinset] at hv'
      exact hn hv' 
  have hl := card_lt_card hsub
  change ((G m).neighborFinset u).card < ((univ : Finset (V m)).erase u).card at hl
  rw [card_neighborFinset_eq_degree,card_erase_of_mem (mem_univ _),card_univ] at hl
  omega

theorem slater_exact (m : ℕ) (hm : 0<m) : slaterNumber m = 2 := by
  let A : Set ℕ := {s | ∃ S : Finset (V m), S.card=s ∧ SlaterWitness (G m) S}
  have hw : 2 ∈ A := slater_witness m hm
  have hu : slaterNumber m ≤ 2 := Nat.sInf_le hw
  apply le_antisymm hu
  by_contra! h
  obtain ⟨S,hc,hs⟩ := Nat.sInf_mem (s:=A) ⟨2,hw⟩
  have hsmall : S.card=0 ∨ S.card=1 := by change S.card = slaterNumber m at hc; omega
  rcases hsmall with hz|ho
  · have e := card_eq_zero.mp hz
    subst S
    simp [SlaterWitness,V] at hs
  · obtain ⟨u,he⟩ := card_eq_one.mp ho
    subst S
    have hn := degree_plus_one_lt m hm u
    simp only [SlaterWitness,card_singleton,sum_singleton] at hs
    omega

theorem fixed_burning_and_slater_unbounded_power (m : ℕ) (hm : 0<m) :
    (G m).Connected ∧ burningNumber m=3 ∧ slaterNumber m=2 ∧ powerNumber m=m+1 :=
  ⟨connected m,burning_exact m hm,slater_exact m hm,power_exact m hm⟩

#print axioms fixed_burning_and_slater_unbounded_power
end FixedParameters
