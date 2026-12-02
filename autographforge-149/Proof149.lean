import Mathlib.Tactic.FinCases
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
