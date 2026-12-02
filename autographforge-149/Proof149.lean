import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CographBurning
open Finset SimpleGraph

/-- Standard power-domination process: the closed neighborhood of S is initially
observed; a monitored vertex can subsequently force its unique unmonitored neighbor.
We take all currently possible forces together in each round. -/
def Observed {α : Type*} [DecidableEq α] (H : SimpleGraph α) (S : Finset α) : ℕ → α → Prop
  | 0,v => v ∈ S ∨ ∃ u ∈ S, H.Adj u v
  | t+1,v => Observed H S t v ∨ ∃ u, Observed H S t u ∧ H.Adj u v ∧
        ∀ w, H.Adj u w → ¬Observed H S t w → w=v

def PowerDominates {α : Type*} [DecidableEq α] (H : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ v, ∃ t, Observed H S t v

def BurnsIn {α : Type*} (H : SimpleGraph α) (b : ℕ) : Prop :=
  ∃ source : Fin b → α, ∀ v, ∃ i : Fin b, H.dist v (source i) ≤ b-1-i.val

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

end CographBurning

namespace CographBurning
open Finset SimpleGraph

/-- This is the literal P₄-free predicate in the pinned AutoGraphForge Lean
definitions, expressed in terms of its six potential edges. -/
def Cograph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d →
    ¬ G.Adj a c → ¬ G.Adj b d → G.Adj a d

private def restr {V : Type*} (H : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := x ∈ S ∧ y ∈ S ∧ H.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.2.2⟩

private theorem walk_closed {V : Type*} {H : SimpleGraph V} {P : V → Prop}
    (stable : ∀ {u v}, H.Adj u v → P u → P v)
    {u v : V} (w : H.Walk u v) (hu : P u) : P v := by
  induction w with
  | nil => exact hu
  | cons h _ ih => exact ih (stable h hu)

private theorem boundary {V : Type*} {H : SimpleGraph V} {P : V → Prop}
    {u v : V} (w : H.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ x y, H.Adj x y ∧ P x ∧ ¬ P y ∧ H.Reachable u x := by
  classical
  induction w with
  | nil => exact (hv hu).elim
  | @cons a b c h _ ih =>
    by_cases hb : P b
    · obtain ⟨x,y,hxy,hx,hy,hr⟩ := ih hb hv
      exact ⟨x,y,hxy,hx,hy,h.reachable.trans hr⟩
    · exact ⟨a,b,h,hu,hb,.rfl⟩

private def JoinOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ¬ (restr Gᶜ S).Reachable x y

private theorem adj_between {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (h : ¬ (restr Gᶜ S).Reachable x y) :
    G.Adj x y := by
  classical
  by_contra hn
  have ne : x ≠ y := fun e => h (e ▸ .rfl)
  exact h ((show (restr Gᶜ S).Adj x y from ⟨hx,hy,ne,hn⟩).reachable)

private theorem start {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (ha : G.Adj x y) : JoinOn G {x,y} := by
  refine ⟨x,by simp,y,by simp,?_⟩
  rintro ⟨w⟩
  have closed : ∀ {u v : V}, (restr Gᶜ {x,y}).Adj u v → u=x → v=x := by
    intro u v h e
    subst u
    have hv : v ∈ ({x,y} : Finset V) := h.2.1
    rcases mem_insert.mp hv with e | e
    · exact e
    · obtain rfl := mem_singleton.mp e
      exact (h.2.2.2 ha).elim
  exact ha.ne (walk_closed closed w rfl).symm

private theorem grow {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {x y v : V} (hx : x∈S) (hy : y∈S) (hn : ¬ (restr Gᶜ S).Reachable x y)
    (all : ∀ z ∈ S, (restr Gᶜ S).Reachable x z → G.Adj v z) :
    JoinOn G (insert v S) := by
  refine ⟨x,mem_insert_of_mem hx,y,mem_insert_of_mem hy,?_⟩
  rintro ⟨w⟩
  have stable : ∀ {a b : V}, (restr Gᶜ (insert v S)).Adj a b →
      (a ∈ S ∧ (restr Gᶜ S).Reachable x a) → b ∈ S ∧ (restr Gᶜ S).Reachable x b := by
    intro a b hab ha
    obtain ⟨_,hb,hc⟩ := hab
    rcases mem_insert.mp hb with rfl|hb
    · exact (hc.2 (all a ha.1 ha.2).symm).elim
    · exact ⟨hb,ha.2.trans ((show (restr Gᶜ S).Adj a b from ⟨ha.1,hb,hc⟩).reachable)⟩
  exact hn (walk_closed stable w ⟨hx,.rfl⟩).2

/-- A connected nontrivial cograph has disconnected complement. We prove it
directly by extending a maximal induced vertex set whose complement already
has two components, so no cograph decomposition is assumed. -/
theorem complement_disconnected {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hc : G.Connected) (hp : Cograph G) :
    ∃ a b : V, ¬ Gᶜ.Reachable a b := by
  classical
  obtain ⟨x⟩ := hc.nonempty
  obtain ⟨y,hy⟩ := hc.preconnected.exists_adj_of_nontrivial x
  let choices := (univ : Finset (Finset V)).filter (JoinOn G)
  have hn : choices.Nonempty := ⟨{x,y},mem_filter.mpr ⟨mem_univ _,start hy⟩⟩
  obtain ⟨S,hS,maxS⟩ := Finset.exists_max_image choices Finset.card hn
  obtain ⟨u,hu,w,hw,hnuw⟩ := (mem_filter.mp hS).2
  have hfull : S=univ := by
    by_contra hnu
    obtain ⟨v,hv,a,ha,hva⟩ : ∃ v ∉ S, ∃ a ∈ S, G.Adj v a := by
      by_contra! hnone
      obtain ⟨z,hz⟩ : ∃ z, z∉S := by
        by_contra! h; exact hnu (eq_univ_of_forall h)
      obtain ⟨p⟩ := hc.preconnected u z
      have stable : ∀ {i j : V}, G.Adj i j → i∈S → j∈S := by
        intro i j h hi
        by_contra hj
        exact hnone j hj i hi h.symm
      exact hz (walk_closed stable p hu)
    let H := restr Gᶜ S
    have ngrow (b : V) (hb : b∈S) (b' : V) (hb' : b'∈S)
        (hn : ¬ H.Reachable b b') :
        ∃ c ∈ S, H.Reachable b c ∧ ¬G.Adj v c := by
      by_contra! hall
      have hnext : JoinOn G (insert v S) := grow hb hb' hn hall
      have hcnext := maxS (insert v S) (mem_filter.mpr ⟨mem_univ _,hnext⟩)
      rw [card_insert_of_notMem hv] at hcnext
      omega
    obtain ⟨b,hb,hab⟩ : ∃ b ∈ S, ¬ H.Reachable a b := by
      by_cases h : H.Reachable a u
      · exact ⟨w,hw,fun h' => hnuw (h.symm.trans h')⟩
      · exact ⟨u,hu,h⟩
    obtain ⟨c,hcS,hac,hvc⟩ := ngrow a ha b hb hab
    obtain ⟨z,hz,hbz,hvz⟩ := ngrow b hb a ha (fun h => hab h.symm)
    obtain ⟨p⟩ := hac
    obtain ⟨i,j,hij,hvi,hvj,hai⟩ := boundary (P:=fun q => G.Adj v q) p hva hvc
    change i∈S ∧ j∈S ∧ Gᶜ.Adj i j at hij
    have haj : H.Reachable a j := hai.trans ((show H.Adj i j from hij).reachable)
    have hiz : ¬ H.Reachable i z := fun h => hab (hai.trans (h.trans hbz.symm))
    have hjz : ¬ H.Reachable j z := fun h => hab (haj.trans (h.trans hbz.symm))
    have h1 := adj_between hij.1 hz hiz
    have h2 := adj_between hij.2.1 hz hjz
    exact hvj (hp v i z j hvi h1 h2.symm hvz hij.2.2.2)
  rw [hfull] at hnuw
  refine ⟨u,w,?_⟩
  intro hr
  have hm : Gᶜ ≤ restr Gᶜ (univ : Finset V) := fun _ _ h => ⟨mem_univ _,mem_univ _,h⟩
  exact hnuw (hr.mono hm)

#print axioms complement_disconnected
end CographBurning

namespace CographBurning
open Finset SimpleGraph

noncomputable def burn {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {b | BurnsIn H b}

noncomputable def power {V : Type*} [DecidableEq V] (H : SimpleGraph V) : ℕ :=
  sInf {s | ∃ S : Finset V, S.card=s ∧ PowerDominates H S}

private theorem burn_attained {V : Type*} [Fintype V] (H : SimpleGraph V) : BurnsIn H (burn H) := by
  apply Nat.sInf_mem (s:={n | BurnsIn H n})
  let e := Fintype.equivFin V
  refine ⟨_,e.symm,?_⟩
  intro v
  exact ⟨e v,by rw [e.symm_apply_apply,SimpleGraph.dist_self]; omega⟩

private theorem at_least_two {V : Type*} [Fintype V] [Nontrivial V] {H : SimpleGraph V}
    (hc : H.Connected) : 2 ≤ burn H := by
  by_contra! h
  have eq : burn H=0 ∨ burn H=1 := by omega
  have hb := burn_attained H
  rcases eq with e|e
  · rw [e] at hb
    obtain ⟨v⟩ := hc.nonempty
    obtain ⟨src,cover⟩ := hb
    obtain ⟨i,_⟩ := cover v
    exact Fin.elim0 i
  · rw [e] at hb
    obtain ⟨src,cover⟩ := hb
    have same (v : V) : v=src 0 := by
      obtain ⟨i,hi⟩ := cover v
      have ei : i = 0 := Subsingleton.elim _ _
      subst i
      exact hc.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hi)
    obtain ⟨a,b,hn⟩ := exists_pair_ne V
    exact hn ((same a).trans (same b).symm)

private theorem power_suffices {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {S : Finset V} (hs : PowerDominates H S) : power H ≤ S.card :=
  Nat.sInf_le (s:={s | ∃ S : Finset V, S.card=s ∧ PowerDominates H S}) ⟨S,rfl,hs⟩

private theorem reach_consequence {V : Type*} {H : SimpleGraph V} {a b : V}
    (h : ¬ Hᶜ.Reachable a b) : H.Adj a b := by
  classical
  by_contra hn
  have ne : a≠b := fun e => h (e ▸ .rfl)
  exact h ((show Hᶜ.Adj a b from ⟨ne,hn⟩).reachable)

/-- P₄-free connected graphs admit two vertices whose closed neighborhoods
cover the graph; each may be picked from a different complement component. -/
theorem cograph_two_seeds {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {H : SimpleGraph V} (hc : H.Connected) (hp : Cograph H) :
    ∃ a b : V, a≠b ∧ PowerDominates H {a,b} := by
  classical
  obtain ⟨a,b,hn⟩ := complement_disconnected hc hp
  have hab : a≠b := (reach_consequence hn).ne
  refine ⟨a,b,hab,?_⟩
  intro v
  refine ⟨0,Or.inr ?_⟩
  by_cases hv : Hᶜ.Reachable a v
  · have hh : ¬ Hᶜ.Reachable b v := fun h => hn (hv.trans h.symm)
    exact ⟨b,by simp,reach_consequence hh⟩
  · exact ⟨a,by simp,reach_consequence hv⟩

/-- Exact normalized AutoGraphForge row 149. -/
theorem power_add_one_le_burning {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {H : SimpleGraph V} (hc : H.Connected) (hp : Cograph H) :
    power H+1 ≤ burn H := by
  have hb := at_least_two hc
  by_cases he : burn H ≤ 2
  · obtain ⟨r,hr⟩ := one_power_seed_of_burns_at_most_two hc (burn_attained H) he
    have hp := power_suffices hr
    simp at hp
    omega
  · obtain ⟨a,b,hab,hpow⟩ := cograph_two_seeds hc hp
    have hp := power_suffices hpow
    simp [hab] at hp
    omega

#print axioms power_add_one_le_burning
end CographBurning

namespace CographBurning
open Finset SimpleGraph

def UniversalVertex {V : Type*} (H : SimpleGraph V) (x : V) : Prop :=
  ∀ y, x≠y → H.Adj x y

/-- Two vertices from different complement components have adjacent open
neighborhoods collectively covering the entire graph, including both seeds. -/
theorem cograph_open_cover {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {H : SimpleGraph V} (hc : H.Connected) (hp : Cograph H) :
    ∃ a b : V, H.Adj a b ∧ ∀ v, H.Adj a v ∨ H.Adj b v := by
  classical
  obtain ⟨a,b,hn⟩ := complement_disconnected hc hp
  refine ⟨a,b,reach_consequence hn,?_⟩
  intro v
  by_cases hv : Hᶜ.Reachable a v
  · have hh : ¬ Hᶜ.Reachable b v := fun h => hn (hv.trans h.symm)
    exact Or.inr (reach_consequence hh)
  · exact Or.inl (reach_consequence hv)

def DomSet {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v∈S ∨ ∃ u∈S, H.Adj u v

def TotalDomSet {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u∈S, H.Adj u v

noncomputable def domination {V : Type*} [DecidableEq V] (H : SimpleGraph V) : ℕ :=
  sInf {s | ∃ S : Finset V, S.card=s ∧ DomSet H S}

noncomputable def totalDomination {V : Type*} [DecidableEq V] (H : SimpleGraph V) : ℕ :=
  sInf {s | ∃ S : Finset V, S.card=s ∧ TotalDomSet H S}

def SlaterWitness {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (S : Finset V) : Prop :=
  Fintype.card V ≤ S.card+∑ v∈S, H.degree v

noncomputable def slater {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : ℕ :=
  sInf {s | ∃ S : Finset V, S.card=s ∧ SlaterWitness H S}

def RadBound {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ x : V, ∀ v, H.dist x v ≤ r

noncomputable def radius {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {r | RadBound H r}

private theorem dom_bounds {V : Type*} [DecidableEq V] [Nonempty V]
    {H : SimpleGraph V} {a b : V} (hab : H.Adj a b) (cover : ∀ v, H.Adj a v ∨ H.Adj b v) :
    1 ≤ domination H ∧ domination H ≤ 2 ∧
      (domination H=1 ↔ ∃ x, UniversalVertex H x) := by
  let A : Set ℕ := {s | ∃ S : Finset V, S.card=s ∧ DomSet H S}
  have hw : 2 ∈ A := by
    refine ⟨{a,b},by simp [hab.ne],?_⟩
    intro v
    rcases cover v with h|h
    · exact Or.inr ⟨a,by simp,h⟩
    · exact Or.inr ⟨b,by simp,h⟩
  obtain ⟨S,hS,hD⟩ := Nat.sInf_mem (s:=A) ⟨2,hw⟩
  change S.card = domination H at hS
  have hn : 1 ≤ domination H := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rcases hD v with h|⟨j,h,_⟩
    · exact hS ▸ card_pos.mpr ⟨v,h⟩
    · exact hS ▸ card_pos.mpr ⟨j,h⟩
  refine ⟨hn,Nat.sInf_le hw,?_⟩
  constructor
  · intro h
    obtain ⟨x,e⟩ := card_eq_one.mp (hS.trans h)
    subst S
    refine ⟨x,?_⟩
    intro y hxy
    rcases hD y with h|⟨j,h,ha⟩
    · exact (hxy (mem_singleton.mp h).symm).elim
    · obtain rfl := mem_singleton.mp h
      exact ha
  · rintro ⟨x,hx⟩
    have hg : 1 ∈ A := by
      refine ⟨{x},card_singleton _,?_⟩
      intro y
      by_cases e : y=x
      · exact Or.inl (mem_singleton.mpr e)
      · exact Or.inr ⟨x,mem_singleton_self _,hx y (Ne.symm e)⟩
    exact le_antisymm (Nat.sInf_le hg) hn

private theorem slater_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {a b : V} (hab : H.Adj a b)
    (cover : ∀ v, H.Adj a v ∨ H.Adj b v) :
    1 ≤ slater H ∧ slater H ≤ 2 ∧ (slater H=1 ↔ ∃ x, UniversalVertex H x) := by
  let A : Set ℕ := {s | ∃ S : Finset V, S.card=s ∧ SlaterWitness H S}
  have huv : H.neighborFinset a ∪ H.neighborFinset b = univ := by
    apply eq_univ_of_forall
    intro v
    simpa [mem_union,mem_neighborFinset] using cover v
  have hdeg : Fintype.card V ≤ H.degree a+H.degree b := by
    have h := Finset.card_union_le (H.neighborFinset a) (H.neighborFinset b)
    simpa [huv,card_neighborFinset_eq_degree] using h
  have hw : 2 ∈ A := by
    refine ⟨{a,b},by simp [hab.ne],?_⟩
    simp [SlaterWitness,hab.ne]
    omega
  obtain ⟨S,hS,hW⟩ := Nat.sInf_mem (s:=A) ⟨2,hw⟩
  change S.card = slater H at hS
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hn : 1 ≤ slater H := by
    by_contra! h
    have e : S=∅ := card_eq_zero.mp (by omega)
    simp [SlaterWitness,e] at hW
  refine ⟨hn,Nat.sInf_le hw,?_⟩
  constructor
  · intro h
    obtain ⟨x,e⟩ := card_eq_one.mp (hS.trans h)
    subst S
    have hxd : Fintype.card V ≤ 1+H.degree x := by simpa [SlaterWitness] using hW
    have hov : H.neighborFinset x ⊆ (univ : Finset V).erase x := by
      intro y hy
      rw [mem_neighborFinset] at hy
      exact mem_erase.mpr ⟨hy.ne.symm,mem_univ _⟩
    have hrev : H.neighborFinset x = (univ : Finset V).erase x := by
      apply eq_of_subset_of_card_le hov
      rw [card_erase_of_mem (mem_univ _),card_univ,card_neighborFinset_eq_degree]
      omega
    refine ⟨x,fun y hxy => ?_⟩
    have he : y∈H.neighborFinset x := hrev.symm ▸ (mem_erase.mpr ⟨hxy.symm,mem_univ _⟩)
    rwa [mem_neighborFinset] at he
  · rintro ⟨x,hx⟩
    have he : H.neighborFinset x = (univ : Finset V).erase x := by
      ext y
      simp only [mem_neighborFinset,mem_erase,mem_univ,and_true]
      exact ⟨fun h => h.ne.symm,fun h => hx y h.symm⟩
    have hxd : Fintype.card V ≤ 1+H.degree x := by
      rw [← card_neighborFinset_eq_degree,he,card_erase_of_mem (mem_univ _),card_univ]
      omega
    have hmem : 1 ∈ A := ⟨{x},card_singleton _,by simpa [SlaterWitness] using hxd⟩
    exact le_antisymm (Nat.sInf_le hmem) hn

private theorem radius_bounds {V : Type*} [Nontrivial V] {H : SimpleGraph V}
    (hc : H.Connected) {a b : V} (hab : H.Adj a b) (cover : ∀ v, H.Adj a v ∨ H.Adj b v) :
    1 ≤ radius H ∧ radius H ≤ 2 ∧ (radius H=1 ↔ ∃ x, UniversalVertex H x) := by
  let A : Set ℕ := {s | RadBound H s}
  have hw : 2∈A := by
    refine ⟨a,fun v => ?_⟩
    rcases cover v with h|h
    · exact (H.dist_eq_one_iff_adj.mpr h).le.trans (by decide)
    · exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons h .nil))).trans
        (by change 2 ≤ 2; decide)
  obtain ⟨x,hx⟩ := Nat.sInf_mem (s:=A) ⟨2,hw⟩
  have hdist (v : V) : H.dist x v ≤ radius H := hx v
  have hn : 1 ≤ radius H := by
    by_contra! h
    obtain ⟨u,v,he⟩ := exists_pair_ne V
    have same (y : V) : x=y := hc.dist_eq_zero_iff.mp (by have := hdist y; omega)
    exact he ((same u).symm.trans (same v))
  refine ⟨hn,Nat.sInf_le hw,?_⟩
  constructor
  · intro he
    refine ⟨x,fun y hxy => H.dist_eq_one_iff_adj.mp ?_⟩
    have hh := hdist y
    have hz : H.dist x y ≠ 0 := fun h => hxy (hc.dist_eq_zero_iff.mp h)
    omega
  · rintro ⟨y,hy⟩
    have hmem : 1∈A := by
      refine ⟨y,fun v => ?_⟩
      by_cases e : y=v
      · subst v; simp
      · exact (H.dist_eq_one_iff_adj.mpr (hy v e)).le
    exact le_antisymm (Nat.sInf_le hmem) hn

/-- Exact normalized rows 140 and 143: the three invariants agree, and the
common value is one precisely in the presence of a universal vertex. -/
theorem cograph_radius_domination_slater {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hc : H.Connected) (hp : Cograph H) :
    domination H = slater H ∧ radius H = slater H ∧
      (slater H=1 ↔ ∃ x, UniversalVertex H x) := by
  classical
  obtain ⟨a,b,hab,cover⟩ := cograph_open_cover hc hp
  obtain ⟨hd0,hd2,hd⟩ := dom_bounds hab cover
  obtain ⟨hs0,hs2,hs⟩ := slater_bounds hab cover
  obtain ⟨hr0,hr2,hr⟩ := radius_bounds hc hab cover
  refine ⟨?_,?_,hs⟩
  · by_cases h : slater H=1
    · exact (hd.mpr (hs.mp h)).trans h.symm
    · have h' : domination H ≠ 1 := fun h' => h (hs.mpr (hd.mp h'))
      omega
  · by_cases h : slater H=1
    · exact (hr.mpr (hs.mp h)).trans h.symm
    · have h' : radius H ≠ 1 := fun h' => h (hs.mpr (hr.mp h'))
      omega

#print axioms cograph_radius_domination_slater
end CographBurning

namespace CographBurning
open Finset SimpleGraph

/-- The open-cover pair is minimum, since no singleton can totally dominate
its own seed in a loopless graph. -/
theorem cograph_total_domination_eq_two {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {H : SimpleGraph V} (hc : H.Connected) (hp : Cograph H) :
    totalDomination H = 2 := by
  obtain ⟨a,b,hab,cover⟩ := cograph_open_cover hc hp
  let A : Set ℕ := {s | ∃ S : Finset V, S.card=s ∧ TotalDomSet H S}
  have hw : 2∈A := by
    refine ⟨{a,b},by simp [hab.ne],?_⟩
    intro v
    rcases cover v with h|h
    · exact ⟨a,by simp,h⟩
    · exact ⟨b,by simp,h⟩
  obtain ⟨S,hS,hT⟩ := Nat.sInf_mem (s:=A) ⟨2,hw⟩
  change S.card = totalDomination H at hS
  have hn : 2 ≤ S.card := by
    obtain ⟨u,hu,_⟩ := hT a
    obtain ⟨v,hv,hvu⟩ := hT u
    have q : ({v,u} : Finset V) ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl|e
      · exact hv
      · exact (mem_singleton.mp e).symm ▸ hu
    have c : ({v,u} : Finset V).card = 2 := by simp [hvu.ne]
    exact c ▸ card_le_card q
  exact le_antisymm (Nat.sInf_le hw) (hS ▸ hn)

#print axioms cograph_total_domination_eq_two
end CographBurning

namespace CographBurning
open Finset SimpleGraph
open scoped ENat

def NoIsolated {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ v, ∃ w, H.Adj v w

noncomputable def componentCount {V : Type*} (H : SimpleGraph V) : ℕ :=
  Nat.card H.ConnectedComponent

private theorem component_pair {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hp : Cograph H) (hi : NoIsolated H) (C : H.ConnectedComponent) :
    ∃ a b : V, a ∈ C ∧ b ∈ C ∧ H.Adj a b ∧ ∀ v ∈ C, H.Adj a v ∨ H.Adj b v := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hc : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  obtain ⟨v,hv⟩ := hc.nonempty
  obtain ⟨w,haw⟩ := hi v
  let _ : Nontrivial C :=
    ⟨⟨⟨v,hv⟩,⟨w,C.mem_supp_of_adj_mem_supp hv haw⟩,fun e => haw.ne (congrArg Subtype.val e)⟩⟩
  have hpc : Cograph C.toSimpleGraph := by
    intro a b c d ab bc cd ac bd
    exact hp a b c d ab bc cd ac bd
  obtain ⟨a,b,hab,hcover⟩ := cograph_open_cover hc hpc
  exact ⟨a,b,a.2,b.2,hab,fun v hv => hcover ⟨v,hv⟩⟩

private theorem total_domination_lower_count {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} (h : TotalDomSet H S) :
    2*componentCount H ≤ S.card := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have chooseTwo (C : H.ConnectedComponent) :
      ∃ (a b : S), H.connectedComponentMk a=C ∧ H.connectedComponentMk b=C ∧ a≠b := by
    obtain ⟨v,hv⟩ := C.connected_toSimpleGraph.nonempty
    obtain ⟨a,ha,hadj⟩ := h v
    obtain ⟨b,hb,hbadj⟩ := h a
    have hcA : H.connectedComponentMk a=C :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hv
    have hcB : H.connectedComponentMk b=C :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj hbadj).trans hcA
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,hcA,hcB,fun he => hbadj.ne (congrArg Subtype.val he).symm⟩
  choose a b hA hB hne using chooseTwo
  let f : H.ConnectedComponent × Bool → S := fun p => if p.2 then a p.1 else b p.1
  have tag (p : H.ConnectedComponent × Bool) : H.connectedComponentMk (f p) = p.1 := by
    rcases p with ⟨C,c⟩
    cases c <;> simp [f,hA,hB]
  have hinj : Function.Injective f := by
    rintro ⟨C,c⟩ ⟨D,d⟩ he
    have hd : C=D := (tag (C,c)).symm.trans ((congrArg (fun x : S => H.connectedComponentMk x) he).trans (tag (D,d)))
    subst D
    cases c <;> cases d <;> simp_all [f]
    exact hne _ he.symm
  have hc := Fintype.card_le_of_injective f hinj
  simpa [componentCount,Nat.card_eq_fintype_card,Nat.mul_comm] using hc

/-- On every cograph on which total domination is defined, its total domination
number is twice its number of connected components. -/
theorem cograph_total_domination_components {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hp : Cograph H) (hi : NoIsolated H) :
    totalDomination H = 2*componentCount H := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  choose a b ha hb hab hc using fun C => component_pair hp hi C
  let S := (univ.image a) ∪ (univ.image b)
  have ht : TotalDomSet H S := by
    intro v
    let C := H.connectedComponentMk v
    have hv : v ∈ C := ConnectedComponent.connectedComponentMk_mem
    rcases hc C v hv with h|h
    · exact ⟨a C,mem_union_left _ (mem_image.mpr ⟨C,mem_univ _,rfl⟩),h⟩
    · exact ⟨b C,mem_union_right _ (mem_image.mpr ⟨C,mem_univ _,rfl⟩),h⟩
  let A : Set ℕ := {s | ∃ T : Finset V, T.card=s ∧ TotalDomSet H T}
  have hw : S.card∈A := ⟨S,rfl,ht⟩
  have hS : S.card ≤ 2*componentCount H := by
    have ha' : (univ.image a).card ≤ componentCount H := by
      simpa [componentCount,Nat.card_eq_fintype_card] using (card_image_le (s:=univ) (f:=a))
    have hb' : (univ.image b).card ≤ componentCount H := by
      simpa [componentCount,Nat.card_eq_fintype_card] using (card_image_le (s:=univ) (f:=b))
    have hs := card_union_le (univ.image a) (univ.image b)
    change S.card ≤ _ at hs
    omega
  obtain ⟨T,hT,hTD⟩ := Nat.sInf_mem (s:=A) ⟨S.card,hw⟩
  change T.card=totalDomination H at hT
  exact le_antisymm ((Nat.sInf_le hw).trans hS) (hT ▸ total_domination_lower_count hTD)

private theorem component_missed {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {S : Finset V} (C : H.ConnectedComponent) (h : ∀ u ∈ S, H.connectedComponentMk u≠C) :
    ∀ t v, H.connectedComponentMk v=C → ¬ Observed H S t v := by
  intro t
  induction t with
  | zero =>
    intro v hv ho
    rcases ho with hs|⟨u,hu,ha⟩
    · exact h v hs hv
    · exact h u hu ((ConnectedComponent.connectedComponentMk_eq_of_adj ha).trans hv)
  | succ t ih =>
    intro v hv ho
    rcases ho with ho|⟨u,hu,ha,_⟩
    · exact ih v hv ho
    · exact ih u ((ConnectedComponent.connectedComponentMk_eq_of_adj ha).trans hv) hu

theorem power_at_least_components {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) : componentCount H ≤ power H := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let A : Set ℕ := {s | ∃ T : Finset V, T.card=s ∧ PowerDominates H T}
  have hw : (univ : Finset V).card∈A := ⟨univ,rfl,fun v => ⟨0,Or.inl (mem_univ v)⟩⟩
  obtain ⟨S,hS,hP⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=power H at hS
  have pick (C : H.ConnectedComponent) : ∃ v : S, H.connectedComponentMk v=C := by
    by_contra! hnone
    obtain ⟨v,hv⟩ := C.connected_toSimpleGraph.nonempty
    obtain ⟨t,ht⟩ := hP v
    exact component_missed C (fun u hu => hnone ⟨u,hu⟩) t v hv ht
  choose p hp using pick
  have inj : Function.Injective p := by
    intro C D e
    exact (hp C).symm.trans (e ▸ hp D)
  rw [← hS]
  simpa [componentCount,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective p inj

/-- Normalized AutoGraphForge row 135 on the domain of defined total
domination (graphs without isolated vertices). -/
theorem cograph_total_le_twice_power {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hp : Cograph H) (hi : NoIsolated H) :
    totalDomination H ≤ 2*power H := by
  rw [cograph_total_domination_components hp hi]
  exact Nat.mul_le_mul_left _ (power_at_least_components H)

#print axioms cograph_total_domination_components
#print axioms cograph_total_le_twice_power
end CographBurning

namespace CographBurning
open Finset SimpleGraph
open scoped ENat

/-- The same burning cover, with infinite distance between components. -/
def BurnsInExtended {V : Type*} (H : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ src : Fin b → V, ∀ v, ∃ i : Fin b, H.edist v (src i) ≤ ((b-1-i.val : ℕ) : ℕ∞)

noncomputable def burningExtended {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {b | BurnsInExtended H b}

private theorem burningExtended_attained {V : Type*} [Fintype V] (H : SimpleGraph V) :
    BurnsInExtended H (burningExtended H) := by
  apply Nat.sInf_mem (s:={n | BurnsInExtended H n})
  let e := Fintype.equivFin V
  refine ⟨_,e.symm,?_⟩
  intro v
  exact ⟨e v,by simp⟩

/-- Every component with at least two vertices needs a source strictly before
the last ignition. A single final source only covers itself. -/
theorem one_more_round_than_components {V : Type*} [Fintype V] [Nonempty V]
    {H : SimpleGraph V} (hi : NoIsolated H) :
    componentCount H+1 ≤ burningExtended H := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let b := burningExtended H
  obtain ⟨src,cover⟩ := burningExtended_attained H
  have pos : 0 < b := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨i,_⟩ := cover v
    exact Nat.zero_lt_of_lt i.isLt
  let last : Fin b := ⟨b-1,by omega⟩
  have pick (C : H.ConnectedComponent) : ∃ i : Fin (b-1),
      H.connectedComponentMk (src ⟨i.val,by have := i.isLt; omega⟩)=C := by
    have hex : ∃ v, H.connectedComponentMk v=C ∧ v≠src last := by
      obtain ⟨u,hu⟩ := C.connected_toSimpleGraph.nonempty
      by_cases h : u=src last
      · obtain ⟨v,hv⟩ := hi u
        exact ⟨v,(ConnectedComponent.connectedComponentMk_eq_of_adj hv).symm.trans hu,
          fun e => hv.ne (h.trans e.symm)⟩
      · exact ⟨u,hu,h⟩
    obtain ⟨v,hv,hvlast⟩ := hex
    obtain ⟨i,hd⟩ := cover v
    have neq : i ≠ last := by
      intro e
      subst i
      have hz : b-1-last.val=0 := by simp [last]
      change H.edist v (src last) ≤ ((b-1-last.val : ℕ) : ℕ∞) at hd
      rw [hz] at hd
      exact hvlast (H.edist_eq_zero_iff.mp (by simpa using hd))
    have i_lt : i.val < b-1 := by
      by_contra! h
      exact neq (Fin.ext (by have := i.isLt; change _=b-1; omega))
    have reach : H.Reachable v (src i) := by
      apply H.reachable_of_edist_ne_top
      intro h
      rw [h] at hd
      exact not_le_of_gt (ENat.natCast_lt_top _) hd
    exact ⟨⟨i.val,i_lt⟩,(ConnectedComponent.sound reach).symm.trans hv⟩
  choose q hq using pick
  have hf : Function.Injective q := by
    intro C D e
    have hh := congrArg
      (fun i : Fin (b-1) => H.connectedComponentMk (src ⟨i.val,by have := i.isLt; omega⟩)) e
    exact (hq C).symm.trans (hh.trans (hq D))
  have hc := Fintype.card_le_of_injective q hf
  have hh : componentCount H ≤ b-1 := by
    simpa [componentCount,Nat.card_eq_fintype_card] using hc
  change componentCount H+1 ≤ b
  omega

/-- Normalized AutoGraphForge row 137 on the domain of defined total
domination (graphs without isolated vertices). -/
theorem cograph_total_le_twice_burning_minus_two {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {H : SimpleGraph V} (hp : Cograph H) (hi : NoIsolated H) :
    totalDomination H ≤ 2*burningExtended H-2 := by
  rw [cograph_total_domination_components hp hi]
  have h := one_more_round_than_components hi
  omega

#print axioms one_more_round_than_components
#print axioms cograph_total_le_twice_burning_minus_two
end CographBurning

namespace CographBurning
open Finset SimpleGraph
open scoped ENat

/-- A radius-one ball may leave at most one vertex of its component uncovered. -/
def NearCenter {V : Type*} {H : SimpleGraph V} (C : H.ConnectedComponent) : Prop :=
  ∃ r ∈ C, ∃ s : V, ∀ v ∈ C, v=s ∨ H.edist v r ≤ 1

private noncomputable def componentEquiv {V : Type*} [Finite V] (H : SimpleGraph V) :
    H.ConnectedComponent ≃ Fin (componentCount H) := by
  letI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  exact (Fintype.equivFin _).trans (finCongr Nat.card_eq_fintype_card.symm)

private theorem component_pos {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V) :
    0 < componentCount H := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Nat.zero_lt_of_lt ((componentEquiv H) (H.connectedComponentMk v)).isLt

private theorem component_radius_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hp : Cograph H) (C : H.ConnectedComponent) :
    ∃ r ∈ C, ∀ v ∈ C, H.edist v r ≤ 2 := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hc : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  rcases subsingleton_or_nontrivial C with hs|ht
  · obtain ⟨r,hr⟩ := hc.nonempty
    refine ⟨r,hr,fun v hv => ?_⟩
    have e : v=r := congrArg Subtype.val (hs.elim (⟨v,hv⟩ : C) ⟨r,hr⟩)
    simp [e]
  · have hpc : Cograph C.toSimpleGraph := by
      intro a b c d ab bc cd ac bd
      exact hp a b c d ab bc cd ac bd
    obtain ⟨a,b,hab,cover⟩ := cograph_open_cover hc hpc
    refine ⟨a,a.2,fun v hv => ?_⟩
    have hcov : H.Adj a v ∨ H.Adj b v := cover ⟨v,hv⟩
    have hab' : H.Adj a b := hab
    rcases hcov with h|h
    · rw [H.edist_eq_one_iff_adj.mpr h.symm]
      decide
    · exact (H.edist_le (.cons h.symm (.cons hab'.symm .nil))).trans (by change (2:ℕ∞) ≤ 2; decide)

theorem cograph_burn_le_components_plus_two {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : SimpleGraph V} (hp : Cograph H) :
    burningExtended H ≤ componentCount H+2 := by
  classical
  choose r hr hd using fun C => component_radius_two hp C
  obtain ⟨base⟩ := ‹Nonempty V›
  let c := componentCount H
  let e := componentEquiv H
  let src (i : Fin (c+2)) : V := if h : i.val<c then r (e.symm ⟨i.val,h⟩) else base
  apply Nat.sInf_le (s:={n | BurnsInExtended H n})
  refine ⟨src,?_⟩
  intro v
  let C := H.connectedComponentMk v
  let i := e C
  let j : Fin (c+2) := ⟨i.val,by have := i.isLt; omega⟩
  have hsrc : src j=r C := by
    have hh : j.val<c := i.isLt
    simp [src,hh,j,i,e]
  have hlen : 2 ≤ c+2-1-j.val := by have := i.isLt; change i.val<c at this; dsimp [j]; omega
  have hle : H.edist v (r C) ≤ 2 := hd C v ConnectedComponent.connectedComponentMk_mem
  refine ⟨j,?_⟩
  rw [hsrc]
  exact hle.trans (by exact_mod_cast hlen)

theorem cograph_burn_le_components_plus_one_of_near_center
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : SimpleGraph V} (hp : Cograph H)
    (C : H.ConnectedComponent) (hnear : NearCenter C) :
    burningExtended H ≤ componentCount H+1 := by
  classical
  obtain ⟨r,hr,s,cover⟩ := hnear
  choose a ha hd using fun D => component_radius_two hp D
  let c := componentCount H
  have pos : 0<c := component_pos H
  let t : Fin c := ⟨c-1,by omega⟩
  let e₀ := componentEquiv H
  let e := e₀.trans (Equiv.swap (e₀ C) t)
  have he : e C=t := by simp [e]
  let a' (D : H.ConnectedComponent) := if D=C then r else a D
  let src (i : Fin (c+1)) : V := if h : i.val<c then a' (e.symm ⟨i.val,h⟩) else s
  apply Nat.sInf_le (s:={n | BurnsInExtended H n})
  refine ⟨src,?_⟩
  intro v
  let D := H.connectedComponentMk v
  let i := e D
  let j : Fin (c+1) := ⟨i.val,by have := i.isLt; omega⟩
  have hsrc : src j=a' D := by
    have hh : j.val<c := i.isLt
    simp [src,hh,j,i]
  have hv : v ∈ D := ConnectedComponent.connectedComponentMk_mem
  by_cases hDC : D=C
  · have hvC : v ∈ C := hDC ▸ hv
    rcases cover v hvC with hEq|hdl
    · let last : Fin (c+1) := ⟨c,by omega⟩
      have hh : ¬last.val<c := by dsimp [last]; omega
      refine ⟨last,?_⟩
      have es : src last=s := by simp [src,hh]
      rw [es,hEq,SimpleGraph.edist_self]
      exact bot_le
    · refine ⟨j,?_⟩
      rw [hsrc,show a' D=r by simp [a',hDC]]
      have hj : 1 ≤ c+1-1-j.val := by have := i.isLt; change i.val<c at this; dsimp [j]; omega
      exact hdl.trans (by exact_mod_cast hj)
  · refine ⟨j,?_⟩
    rw [hsrc,show a' D=a D by simp [a',hDC]]
    have hne : i≠t := fun h => hDC (e.injective (h.trans he.symm))
    have hlt : i.val<c-1 := by
      by_contra! h
      exact hne (Fin.ext (by have := i.isLt; change _=c-1; omega))
    have hj : 2 ≤ c+1-1-j.val := by dsimp [j]; omega
    exact (hd D v hv).trans (by exact_mod_cast hj)

#print axioms cograph_burn_le_components_plus_two
#print axioms cograph_burn_le_components_plus_one_of_near_center
end CographBurning

namespace CographBurning
open Finset SimpleGraph
open scoped ENat

private theorem early_component_slots {V : Type*} [Fintype V] [Nonempty V]
    {H : SimpleGraph V} (hi : NoIsolated H)
    {src : Fin (componentCount H+1) → V}
    (cover : ∀ v, ∃ i : Fin (componentCount H+1),
      H.edist v (src i) ≤ ((componentCount H+1-1-i.val : ℕ) : ℕ∞)) :
    Function.Bijective (fun i : Fin (componentCount H) =>
      H.connectedComponentMk (src ⟨i.val,by have := i.isLt; omega⟩)) := by
  let c := componentCount H
  let last : Fin (c+1) := ⟨c,by omega⟩
  have mkSurj : Function.Surjective (fun i : Fin c =>
      H.connectedComponentMk (src ⟨i.val,by have := i.isLt; omega⟩)) := by
    intro C
    have hex : ∃ v, H.connectedComponentMk v=C ∧ v≠src last := by
      obtain ⟨x,hx⟩ := C.connected_toSimpleGraph.nonempty
      by_cases h : x=src last
      · obtain ⟨y,hy⟩ := hi x
        exact ⟨y,(ConnectedComponent.connectedComponentMk_eq_of_adj hy).symm.trans hx,
          fun e => hy.ne (h.trans e.symm)⟩
      · exact ⟨x,hx,h⟩
    obtain ⟨v,hv,hn⟩ := hex
    obtain ⟨i,hd⟩ := cover v
    have hi' : i.val<c := by
      by_contra! h
      have ei : i=last := Fin.ext (by have := i.isLt; change _=c; omega)
      subst i
      have hz : componentCount H+1-1-last.val=0 := by simp [last,c]
      rw [hz] at hd
      exact hn (H.edist_eq_zero_iff.mp (by simpa using hd))
    have reach : H.Reachable v (src i) := by
      apply H.reachable_of_edist_ne_top
      intro h
      rw [h] at hd
      exact not_le_of_gt (ENat.natCast_lt_top _) hd
    exact ⟨⟨i.val,hi'⟩,(ConnectedComponent.sound reach).symm.trans hv⟩
  exact ⟨(Finite.injective_iff_surjective_of_equiv (componentEquiv H).symm).mpr mkSurj,mkSurj⟩

private theorem near_center_of_burning_plus_one {V : Type*} [Fintype V] [Nonempty V]
    {H : SimpleGraph V} (hi : NoIsolated H)
    (h : burningExtended H=componentCount H+1) :
    ∃ C : H.ConnectedComponent, NearCenter C := by
  let c := componentCount H
  have cpos : 0<c := component_pos H
  have hw := burningExtended_attained H
  rw [h] at hw
  obtain ⟨src,cover⟩ := hw
  have hi' := (early_component_slots hi cover).1
  let p : Fin c := ⟨c-1,by omega⟩
  let t : Fin (c+1) := ⟨p.val,by have := p.isLt; omega⟩
  let last : Fin (c+1) := ⟨c,by omega⟩
  let r := src t
  let s := src last
  let C := H.connectedComponentMk r
  refine ⟨C,r,ConnectedComponent.connectedComponentMk_mem,s,?_⟩
  intro v hv
  by_cases hn : v=s
  · exact Or.inl hn
  · right
    obtain ⟨i,hd⟩ := cover v
    have ih : i.val<c := by
      by_contra! h
      have ei : i=last := Fin.ext (by have := i.isLt; change _=c; omega)
      subst i
      have hz : componentCount H+1-1-last.val=0 := by simp [last,c]
      rw [hz] at hd
      exact hn (H.edist_eq_zero_iff.mp (by simpa [s] using hd))
    have reach : H.Reachable v (src i) := by
      apply H.reachable_of_edist_ne_top
      intro h
      rw [h] at hd
      exact not_le_of_gt (ENat.natCast_lt_top _) hd
    have eq : H.connectedComponentMk (src i)=H.connectedComponentMk (src t) :=
      (ConnectedComponent.sound reach).symm.trans hv
    have q : (⟨i.val,ih⟩ : Fin c)=p := hi' eq
    have qval : i.val=p.val := congrArg (fun z : Fin c => z.val) q
    have ac : i=t := Fin.ext qval
    subst i
    have hl : componentCount H+1-1-t.val=1 := by
      change c+1-1-(c-1)=1
      omega
    rw [hl] at hd
    exact hd

/-- Exact burning number of any nonempty cograph with no isolated vertices:
c+1 if one component permits a radius-one center missing at most one vertex,
and c+2 otherwise. -/
theorem cograph_exact_burning_without_isolates {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {H : SimpleGraph V} (hp : Cograph H) (hi : NoIsolated H) :
    (burningExtended H = componentCount H+1 ↔ ∃ C : H.ConnectedComponent, NearCenter C) ∧
    (burningExtended H = componentCount H+2 ↔ ∀ C : H.ConnectedComponent, ¬NearCenter C) := by
  have hl := one_more_round_than_components hi
  have hu := cograph_burn_le_components_plus_two hp
  have first : burningExtended H = componentCount H+1 ↔ ∃ C : H.ConnectedComponent, NearCenter C := by
    refine ⟨near_center_of_burning_plus_one hi,?_⟩
    rintro ⟨C,hC⟩
    exact le_antisymm (cograph_burn_le_components_plus_one_of_near_center hp C hC) hl
  refine ⟨first,?_⟩
  constructor
  · intro h C hC
    have hn := first.mpr ⟨C,hC⟩
    omega
  · intro h
    have hn : burningExtended H ≠ componentCount H+1 := fun e => by
      obtain ⟨C,hC⟩ := first.mp e
      exact h C hC
    omega

#print axioms cograph_exact_burning_without_isolates
end CographBurning

namespace CographBurning
open Finset SimpleGraph
open scoped ENat

/-- Literal claw exclusion from the pinned AutoGraphForge definitions. -/
def ClawFree {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ v a b c : V, H.Adj v a → H.Adj v b → H.Adj v c →
    a ≠ b → a ≠ c → b ≠ c → H.Adj a b ∨ H.Adj a c ∨ H.Adj b c

private theorem component_adj_outside {V : Type*} {H : SimpleGraph V}
    {C : Hᶜ.ConnectedComponent} {a b : V} (ha : a ∉ C) (hb : b ∈ C) : H.Adj a b :=
  reach_consequence (fun h => ha ((ConnectedComponent.sound h).trans hb))

private theorem complement_restrict_eq {V : Type*} {H : SimpleGraph V}
    (C : Hᶜ.ConnectedComponent) : (H.induce C.supp)ᶜ = C.toSimpleGraph := by
  ext a b
  simp [SimpleGraph.compl_adj,ConnectedComponent.toSimpleGraph,Subtype.ext_iff]

private theorem disjoint_internal_components {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hp : Cograph H) (C : Hᶜ.ConnectedComponent) [Nontrivial C] :
    ∃ a b : C, ¬ (H.induce C.supp).Reachable a b := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let K := H.induce C.supp
  have hc : Kᶜ.Connected := by
    change (H.induce C.supp)ᶜ.Connected
    rw [complement_restrict_eq]
    exact C.connected_toSimpleGraph
  by_contra! h
  have hk : K.Connected := ⟨h⟩
  have hkp : Cograph K := fun a b c d ab bc cd ac bd => hp a b c d ab bc cd ac bd
  obtain ⟨a,b,hn⟩ := complement_disconnected hk hkp
  exact hn (hc.preconnected a b)

/-- A lone power seed on a connected claw-free cograph is adjacent to
every vertex except possibly one other vertex. -/
theorem one_power_seed_near_universal {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {H : SimpleGraph V} (hc : H.Connected) (hp : Cograph H) (hcl : ClawFree H)
    {r : V} (hpow : PowerDominates H {r}) :
    ∃ s : V, ∀ v, v=s ∨ v=r ∨ H.Adj r v := by
  classical
  by_contra! h
  obtain ⟨a,har,_,hadj⟩ := h r
  obtain ⟨b,hba,hbr,hbadj⟩ := h a
  let C := Hᶜ.connectedComponentMk r
  have hrC : r∈C := ConnectedComponent.connectedComponentMk_mem
  have haC : a∈C := C.mem_supp_of_adj_mem_supp hrC ⟨har.symm,hadj⟩
  have hbC : b∈C := C.mem_supp_of_adj_mem_supp hrC ⟨hbr.symm,hbadj⟩
  let _ : Nontrivial C := ⟨⟨⟨a,haC⟩,⟨b,hbC⟩,fun e => hba (congrArg Subtype.val e).symm⟩⟩
  let K := H.induce C.supp
  obtain ⟨y,z,hyz⟩ := disjoint_internal_components hp C
  have elsewhere (u : C) : ∃ w : C, ¬ K.Reachable u w := by
    by_cases h : K.Reachable u y
    · exact ⟨z,fun hz => hyz (h.symm.trans hz)⟩
    · exact ⟨y,h⟩
  obtain ⟨x,hx⟩ : ∃ x : V, x∉C := by
    obtain ⟨u,v,hn⟩ := complement_disconnected hc hp
    by_cases hu : u∈C
    · refine ⟨v,fun hv => ?_⟩
      exact hn (C.reachable_of_mem_supp hu hv)
    · exact ⟨u,hu⟩
  have paired (u v : C) (hr : K.Reachable u v) (hne : u≠v) : K.Adj u v := by
    obtain ⟨w,hnuw⟩ := elsewhere u
    have hnvw : ¬K.Reachable v w := fun h => hnuw (hr.trans h)
    have huw : (u : V)≠w := fun he => hnuw (Subtype.ext he ▸ .rfl)
    have hvw : (v : V)≠w := fun he => hnvw (Subtype.ext he ▸ .rfl)
    have huv : (u : V)≠v := fun he => hne (Subtype.ext he)
    have Hx (j : C) : H.Adj x j := component_adj_outside hx j.2
    rcases hcl x u v w (Hx u) (Hx v) (Hx w) huv huw hvw with e|e|e
    · exact e
    · exact (hnuw ((show K.Adj u w from e).reachable)).elim
    · exact (hnvw ((show K.Adj v w from e).reachable)).elim
  have initial (v : V) : Observed H {r} 0 v ↔ v=r ∨ H.Adj r v := by
    simp [Observed]
  have no_link {u v : V} (hu : u∈C) (hv : v∈C)
      (obs : Observed H {r} 0 u) (no : ¬Observed H {r} 0 v) : ¬ H.Adj u v := by
    intro huv
    let rr : C := ⟨r,hrC⟩
    let uu : C := ⟨u,hu⟩
    let vv : C := ⟨v,hv⟩
    have hvne : rr≠vv := fun he => no ((initial v).mpr (Or.inl (congrArg Subtype.val he).symm))
    have reach : K.Reachable rr uu := by
      rcases (initial u).mp obs with hEq|hAd
      · have he : uu=rr := Subtype.ext hEq
        rw [he]
      · exact (show K.Adj rr uu from hAd).reachable
    have hw : K.Reachable rr vv := reach.trans ((show K.Adj uu vv from huv).reachable)
    exact no ((initial v).mpr (Or.inr (paired rr vv hw hvne)))
  have stay (t : ℕ) : ∀ v, Observed H {r} t v → Observed H {r} 0 v := by
    induction t with
    | zero => intro v hv; exact hv
    | succ t ih =>
      intro v ho
      rcases ho with ho|⟨u,hu,huv,force⟩
      · exact ih v ho
      · by_contra no
        have hvC : v∈C := by
          by_contra hh
          exact no ((initial v).mpr (Or.inr (component_adj_outside hh hrC).symm))
        by_cases huC : u∈C
        · exact no_link huC hvC (ih u hu) no huv
        · have hbNo : ¬Observed H {r} t b := fun he => ((initial b).mp (ih b he)).elim hbr hbadj
          have haNo : ¬Observed H {r} t a := fun he => ((initial a).mp (ih a he)).elim har hadj
          exact hba ((force b (component_adj_outside huC hbC) hbNo).trans
            (force a (component_adj_outside huC haC) haNo).symm)
  obtain ⟨t,ht⟩ := hpow a
  exact ((initial a).mp (stay t a ht)).elim har hadj

#print axioms one_power_seed_near_universal
end CographBurning

namespace CographBurning
open Finset SimpleGraph
open scoped ENat

/-- An observation process restricts to any component, with no cross-component
forces. This version assumes that the initial seed set has one seed there. -/
private theorem observed_component_single {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {S : Finset V} (C : H.ConnectedComponent) (r : C)
    (only : ∀ u : C, (u : V)∈S ↔ u=r) :
    ∀ t (v : C), Observed H S t v ↔ Observed C.toSimpleGraph {r} t v := by
  intro t
  induction t with
  | zero =>
    intro v
    constructor
    · intro h
      rcases h with hv|⟨u,hu,ha⟩
      · exact Or.inl (mem_singleton.mpr ((only v).mp hv))
      · let uu : C := ⟨u,C.mem_supp_of_adj_mem_supp v.2 ha.symm⟩
        exact Or.inr ⟨uu,mem_singleton.mpr ((only uu).mp hu),ha⟩
    · intro h
      rcases h with hv|⟨u,hu,ha⟩
      · exact Or.inl ((only v).mpr (mem_singleton.mp hv))
      · exact Or.inr ⟨u,(only u).mpr (mem_singleton.mp hu),ha⟩
  | succ t ih =>
    intro v
    constructor
    · intro h
      rcases h with hv|⟨u,hu,ha,hunique⟩
      · exact Or.inl ((ih v).mp hv)
      · let uu : C := ⟨u,C.mem_supp_of_adj_mem_supp v.2 ha.symm⟩
        refine Or.inr ⟨uu,(ih uu).mp hu,ha,?_⟩
        intro w hadj unobs
        have hn : ¬Observed H S t w := fun ho => unobs ((ih w).mp ho)
        exact Subtype.ext (hunique w hadj hn)
    · intro h
      rcases h with hv|⟨u,hu,ha,hunique⟩
      · exact Or.inl ((ih v).mpr hv)
      · refine Or.inr ⟨(u:V),(ih u).mpr hu,ha,?_⟩
        intro w hadj unobs
        let ww : C := ⟨w,C.mem_supp_of_adj_mem_supp u.2 hadj⟩
        have he : ¬Observed C.toSimpleGraph {r} t ww := fun h => unobs ((ih ww).mpr h)
        exact congrArg Subtype.val (hunique ww hadj he)

private theorem component_near_of_single_seed {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hp : Cograph H) (hcl : ClawFree H) {S : Finset V}
    (hs : PowerDominates H S) (C : H.ConnectedComponent) (r : C)
    (only : ∀ u : C, (u : V)∈S ↔ u=r) : NearCenter C := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rcases subsingleton_or_nontrivial C with hsub|hn
  · refine ⟨r,r.2,r,fun v hv => Or.inl ?_⟩
    exact congrArg Subtype.val (hsub.elim (⟨v,hv⟩ : C) r)
  · let K := C.toSimpleGraph
    have hk : K.Connected := C.connected_toSimpleGraph
    have hkP : Cograph K := fun a b c d ab bc cd ac bd => hp a b c d ab bc cd ac bd
    have hkC : ClawFree K := by
      intro v a b c va vb vc ab ac bc
      exact hcl v a b c va vb vc (fun h => ab (Subtype.ext h))
        (fun h => ac (Subtype.ext h)) (fun h => bc (Subtype.ext h))
    have hpow : PowerDominates K {r} := fun v => by
      obtain ⟨t,ht⟩ := hs v
      exact ⟨t,(observed_component_single C r only t v).mp ht⟩
    obtain ⟨s,hcover⟩ := one_power_seed_near_universal hk hkP hkC hpow
    refine ⟨r,r.2,s,fun v hv => ?_⟩
    rcases hcover ⟨v,hv⟩ with e|e|e
    · exact Or.inl (congrArg Subtype.val e)
    · have h : v=(r:V) := congrArg Subtype.val e
      exact Or.inr (by simp [h])
    · exact Or.inr ((H.edist_eq_one_iff_adj.mpr (show H.Adj r v from e).symm).le)

private theorem all_components_near_when_power_eq_components
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (hp : Cograph H) (hcl : ClawFree H) (eq : power H=componentCount H) :
    ∀ C : H.ConnectedComponent, NearCenter C := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let A : Set ℕ := {s | ∃ T : Finset V, T.card=s ∧ PowerDominates H T}
  have hw : (univ : Finset V).card∈A := ⟨univ,rfl,fun v => ⟨0,Or.inl (mem_univ v)⟩⟩
  obtain ⟨S,hS,hP⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=power H at hS
  have pick (C : H.ConnectedComponent) : ∃ v : S, H.connectedComponentMk v=C := by
    by_contra! hnone
    obtain ⟨v,hv⟩ := C.connected_toSimpleGraph.nonempty
    obtain ⟨t,ht⟩ := hP v
    exact component_missed C (fun u hu => hnone ⟨u,hu⟩) t v hv ht
  choose p ht using pick
  have inj : Function.Injective p := by
    intro C D e
    exact (ht C).symm.trans (e ▸ ht D)
  have heq : Fintype.card H.ConnectedComponent=Fintype.card S := by
    rw [Fintype.card_coe,hS,eq]
    exact Nat.card_eq_fintype_card.symm
  have surj := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq heq)).mp inj
  intro C
  let r : C := ⟨p C,ht C⟩
  have hr : (r:V)∈S := (p C).2
  have only (u : C) : (u:V)∈S ↔ u=r := by
    constructor
    · intro hu
      obtain ⟨D,hd⟩ := surj ⟨u,hu⟩
      have vv : (p D : V) = (u:V) := congrArg Subtype.val hd
      have e : D=C := (ht D).symm.trans ((congrArg H.connectedComponentMk vv).trans u.2)
      subst D
      exact Subtype.ext vv.symm
    · rintro rfl
      exact hr
  exact component_near_of_single_seed hp hcl hP C r only

/-- Exact normalized AutoGraphForge row 280, including disconnected graphs and
isolates. With one seed per component, each component is near-centered; if
there are more seeds, the general component-count plus two upper bound suffices. -/
theorem clawfree_cograph_burning_le_power_add_one
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {H : SimpleGraph V}
    (hp : Cograph H) (hcl : ClawFree H) : burningExtended H ≤ power H+1 := by
  have lo := power_at_least_components H
  by_cases eq : power H=componentCount H
  · obtain ⟨v⟩ := ‹Nonempty V›
    let C := H.connectedComponentMk v
    have hn := all_components_near_when_power_eq_components hp hcl eq C
    rw [eq]
    exact cograph_burn_le_components_plus_one_of_near_center hp C hn
  · have hu := cograph_burn_le_components_plus_two hp
    omega

#print axioms clawfree_cograph_burning_le_power_add_one
end CographBurning

namespace CographBurning
open Finset SimpleGraph
open scoped ENat

theorem standard_ignitions_eq_extended_on_connected {V : Type*} {H : SimpleGraph V}
    (hc : H.Connected) :
    burningExtended H=burn H := by
  have e : {b | BurnsInExtended H b} = {b | BurnsIn H b} := by
    ext b
    change BurnsInExtended H b ↔ BurnsIn H b
    constructor
    · rintro ⟨src,cover⟩
      refine ⟨src,fun v => ?_⟩
      obtain ⟨i,hi⟩ := cover v
      rw [← (hc.preconnected v (src i)).coe_dist_eq_edist] at hi
      exact ⟨i,by exact_mod_cast hi⟩
    · rintro ⟨src,cover⟩
      refine ⟨src,fun v => ?_⟩
      obtain ⟨i,hi⟩ := cover v
      refine ⟨i,?_⟩
      rw [← (hc.preconnected v (src i)).coe_dist_eq_edist]
      exact_mod_cast hi
  exact congrArg sInf e

/-- Equality in the two opposing comparisons on connected claw-free cographs. -/
theorem connected_clawfree_cograph_burning_eq_power_plus_one
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {H : SimpleGraph V}
    (hc : H.Connected) (hp : Cograph H) (hcl : ClawFree H) :
    burn H=power H+1 := by
  let _ : Nonempty V := hc.nonempty
  have h := clawfree_cograph_burning_le_power_add_one hp hcl
  rw [standard_ignitions_eq_extended_on_connected hc] at h
  exact le_antisymm h (power_add_one_le_burning hc hp)

#print axioms connected_clawfree_cograph_burning_eq_power_plus_one
end CographBurning

namespace CographBurning
open Finset SimpleGraph
open scoped ENat

def TriangleFree {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ a b c, H.Adj a b → H.Adj a c → ¬H.Adj b c

/-- A proper Boolean coloring is the bipartite graph predicate. -/
def Bipartite {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ color : V → Bool, ∀ {u v}, H.Adj u v → color u≠color v

private theorem triangle_free_of_bipartite {V : Type*} {H : SimpleGraph V}
    (h : Bipartite H) : TriangleFree H := by
  obtain ⟨col,hc⟩ := h
  intro a b c hab hac hbc
  have ha := hc hab
  have hb := hc hac
  have hd := hc hbc
  cases ea : col a <;> cases eb : col b <;> cases ec : col c <;> simp_all

private theorem one_power_seed_near_trianglefree
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {H : SimpleGraph V}
    (hc : H.Connected) (hp : Cograph H) (ht : TriangleFree H)
    {r : V} (hpow : PowerDominates H {r}) :
    ∃ s : V, ∀ v, v=s ∨ v=r ∨ H.Adj r v := by
  classical
  by_contra! h
  obtain ⟨a,har,_,hadj⟩ := h r
  obtain ⟨b,hba,hbr,hbadj⟩ := h a
  let C := Hᶜ.connectedComponentMk r
  have hrC : r∈C := ConnectedComponent.connectedComponentMk_mem
  have haC : a∈C := C.mem_supp_of_adj_mem_supp hrC ⟨har.symm,hadj⟩
  have hbC : b∈C := C.mem_supp_of_adj_mem_supp hrC ⟨hbr.symm,hbadj⟩
  obtain ⟨x,hx⟩ : ∃ x : V, x∉C := by
    obtain ⟨u,v,hn⟩ := complement_disconnected hc hp
    by_cases hu : u∈C
    · exact ⟨v,fun hv => hn (C.reachable_of_mem_supp hu hv)⟩
    · exact ⟨u,hu⟩
  have inner_indep {u v : V} (hu : u∈C) (hv : v∈C) : ¬ H.Adj u v :=
    ht x u v (component_adj_outside hx hu) (component_adj_outside hx hv)
  have initial (v : V) : Observed H {r} 0 v ↔ v=r ∨ H.Adj r v := by
    simp [Observed]
  have stay (t : ℕ) : ∀ v, Observed H {r} t v → Observed H {r} 0 v := by
    induction t with
    | zero => intro v hv; exact hv
    | succ t ih =>
      intro v ho
      rcases ho with ho|⟨u,hu,huv,force⟩
      · exact ih v ho
      · by_contra no
        have hvC : v∈C := by
          by_contra hh
          exact no ((initial v).mpr (Or.inr (component_adj_outside hh hrC).symm))
        by_cases huC : u∈C
        · exact inner_indep huC hvC huv
        · have hbNo : ¬Observed H {r} t b := fun he => ((initial b).mp (ih b he)).elim hbr hbadj
          have haNo : ¬Observed H {r} t a := fun he => ((initial a).mp (ih a he)).elim har hadj
          exact hba ((force b (component_adj_outside huC hbC) hbNo).trans
            (force a (component_adj_outside huC haC) haNo).symm)
  obtain ⟨t,tobs⟩ := hpow a
  exact ((initial a).mp (stay t a tobs)).elim har hadj

private theorem one_seed_per_component_of_power_eq_components
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (eq : power H=componentCount H) (C : H.ConnectedComponent) :
    ∃ r : C, PowerDominates C.toSimpleGraph {r} := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let A : Set ℕ := {s | ∃ T : Finset V, T.card=s ∧ PowerDominates H T}
  have hw : (univ : Finset V).card∈A := ⟨univ,rfl,fun v => ⟨0,Or.inl (mem_univ v)⟩⟩
  obtain ⟨S,hS,hP⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=power H at hS
  have pick (D : H.ConnectedComponent) : ∃ v : S, H.connectedComponentMk v=D := by
    by_contra! hnone
    obtain ⟨v,hv⟩ := D.connected_toSimpleGraph.nonempty
    obtain ⟨t,ht⟩ := hP v
    exact component_missed D (fun u hu => hnone ⟨u,hu⟩) t v hv ht
  choose p ht using pick
  have inj : Function.Injective p := by
    intro W D e
    exact (ht W).symm.trans (e ▸ ht D)
  have heq : Fintype.card H.ConnectedComponent=Fintype.card S := by
    rw [Fintype.card_coe,hS,eq]
    exact Nat.card_eq_fintype_card.symm
  have surj := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq heq)).mp inj
  let r : C := ⟨p C,ht C⟩
  have hr : (r:V)∈S := (p C).2
  have only (u : C) : (u:V)∈S ↔ u=r := by
    constructor
    · intro hu
      obtain ⟨D,hd⟩ := surj ⟨u,hu⟩
      have vv : (p D : V) = (u:V) := congrArg Subtype.val hd
      have e : D=C := (ht D).symm.trans ((congrArg H.connectedComponentMk vv).trans u.2)
      subst D
      exact Subtype.ext vv.symm
    · rintro rfl
      exact hr
  refine ⟨r,fun v => ?_⟩
  obtain ⟨t,ht⟩ := hP v
  exact ⟨t,(observed_component_single C r only t v).mp ht⟩

private theorem near_center_of_local_cover
    {V : Type*} {H : SimpleGraph V} (C : H.ConnectedComponent) {r : C}
    (h : ∃ s : C, ∀ v : C, v=s ∨ v=r ∨ C.toSimpleGraph.Adj r v) : NearCenter C := by
  obtain ⟨s,hcover⟩ := h
  refine ⟨r,r.2,s,fun v hv => ?_⟩
  rcases hcover ⟨v,hv⟩ with e|e|e
  · exact Or.inl (congrArg Subtype.val e)
  · have h : v=(r:V) := congrArg Subtype.val e
    exact Or.inr (by simp [h])
  · exact Or.inr ((H.edist_eq_one_iff_adj.mpr (show H.Adj r v from e).symm).le)

theorem trianglefree_cograph_burning_le_power_add_one
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {H : SimpleGraph V}
    (hp : Cograph H) (ht : TriangleFree H) : burningExtended H ≤ power H+1 := by
  have lo := power_at_least_components H
  by_cases eq : power H=componentCount H
  · obtain ⟨v⟩ := ‹Nonempty V›
    let C := H.connectedComponentMk v
    let _ : Fintype C := Fintype.ofFinite C
    obtain ⟨r,hr⟩ := one_seed_per_component_of_power_eq_components eq C
    have hn : NearCenter C := by
      rcases subsingleton_or_nontrivial C with hsub|hn
      · exact ⟨r,r.2,r,fun u hu => Or.inl (congrArg Subtype.val (hsub.elim (⟨u,hu⟩ : C) r))⟩
      · have hkP : Cograph C.toSimpleGraph := fun a b c d ab bc cd ac bd => hp a b c d ab bc cd ac bd
        have hkT : TriangleFree C.toSimpleGraph := fun a b c ab ac bc => ht a b c ab ac bc
        exact near_center_of_local_cover C (one_power_seed_near_trianglefree C.connected_toSimpleGraph hkP hkT hr)
    rw [eq]
    exact cograph_burn_le_components_plus_one_of_near_center hp C hn
  · have hu := cograph_burn_le_components_plus_two hp
    omega

/-- Exact normalized AutoGraphForge row 351. -/
theorem bipartite_cograph_burning_le_power_add_one
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {H : SimpleGraph V}
    (hp : Cograph H) (hb : Bipartite H) : burningExtended H ≤ power H+1 :=
  trianglefree_cograph_burning_le_power_add_one hp (triangle_free_of_bipartite hb)

#print axioms trianglefree_cograph_burning_le_power_add_one
#print axioms bipartite_cograph_burning_le_power_add_one
end CographBurning
