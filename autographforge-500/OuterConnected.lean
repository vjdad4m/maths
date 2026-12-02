import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

namespace CographOuterConnected
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)

def Universal (u : V) : Prop := ∀ v, v≠u → G.Adj u v

def Dominates (D : Finset V) : Prop := ∀ x ∉ D, ∃ d∈D, G.Adj x d

def Remaining (D : Finset V) := {v : V | v∉D}
def Outer (D : Finset V) : Prop :=
  D.Nonempty ∧ Dominates G D ∧ (G.induce (Remaining D)).Connected

noncomputable def outerNumber :=
  sInf {n : ℕ | ∃ D : Finset V, Outer G D ∧ D.card=n}

omit [Fintype V] [Nontrivial V] in
private theorem remaining_connected {D : Finset V} {u : V}
    (hu : u∉D) (h : ∀ v∉D, v≠u → G.Adj u v) :
    (G.induce (Remaining D)).Connected := by
  let c : Remaining D := ⟨u,hu⟩
  let : Nonempty (Remaining D) := ⟨c⟩
  have H (v : Remaining D) : (G.induce (Remaining D)).Reachable c v := by
    by_cases hv : v.val=u
    · have eq : v=c := Subtype.ext hv
      rw [eq]
    · exact SimpleGraph.Adj.reachable (show (G.induce (Remaining D)).Adj c v from h v.val v.2 hv)
  exact SimpleGraph.Connected.mk fun u v => (H u).symm.trans (H v)

/-- Universal vertices need not themselves lie in an outer-connected
dominating set: choose a maximum independent set avoiding one. -/
theorem witness_with_universal {u : V} (hu : Universal G u) :
    ∃ D : Finset V, Outer G D ∧ u∉D ∧ D.card≤G.indepNum := by
  classical
  let S := (univ : Finset V).erase u
  let F := S.powerset.filter fun D : Finset V => G.IsIndepSet (↑D : Set V)
  have fne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  obtain ⟨D,hD,hm⟩ := Finset.exists_max_image F Finset.card fne
  obtain ⟨hDS,hI⟩ := mem_filter.mp hD
  have sub := mem_powerset.mp hDS
  have hU : u∉D := fun h => (mem_erase.mp (sub h)).1 rfl
  have grow (v : V) (hv : v≠u) (hvD : v∉D) : ∃ d∈D, G.Adj v d := by
    by_contra hn
    push Not at hn
    have si : G.IsIndepSet (↑(insert v D) : Set V) := by
      intro x hx y hy nxy ex
      change x∈insert v D at hx
      change y∈insert v D at hy
      rcases mem_insert.mp hx with exv|exv <;> rcases mem_insert.mp hy with eyv|eyv
      · exact nxy (exv.trans eyv.symm)
      · rw [exv] at ex
        exact hn y eyv ex
      · rw [eyv] at ex
        exact hn x exv ex.symm
      · exact hI exv eyv nxy ex
    have e : insert v D∈F := mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (mem_erase.mpr ⟨hv,mem_univ _⟩) sub),si⟩
    have h := hm (insert v D) e
    rw [card_insert_of_notMem hvD] at h
    omega
  have hne : D.Nonempty := by
    obtain ⟨v,hv⟩ := exists_ne u
    by_cases h : v∈D
    · exact ⟨v,h⟩
    · obtain ⟨w,hw,_⟩ := grow v hv h
      exact ⟨w,hw⟩
  have H : Dominates G D := by
    intro x h
    by_cases hx : x=u
    · subst x
      obtain ⟨v,hv⟩ := hne
      exact ⟨v,hv,hu v (fun eq => hU (eq ▸ hv))⟩
    · exact grow x hx h
  exact ⟨D,⟨hne,H,remaining_connected G hU (fun v _ hv => hu v hv)⟩,hU,hI.card_le_indepNum⟩

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
private theorem complement_cross {r u v : V}
    (ha : Gᶜ.Reachable r u) (hb : ¬Gᶜ.Reachable r v) : G.Adj u v := by
  by_contra h
  have ne : u≠v := fun eq => hb (eq ▸ ha)
  exact hb (ha.trans ((show Gᶜ.Adj u v from ⟨ne,h⟩).reachable))

omit [Nontrivial V] in
theorem witness_two {a b : V} (hab : ¬Gᶜ.Reachable a b)
    (hu : ¬∃ u, Universal G u) :
    ∃ D : Finset V, Outer G D ∧ D.card=2 := by
  have ne : a≠b := fun eq => hab (eq ▸ Reachable.refl a)
  have nb (u : V) : ∃ v, Gᶜ.Adj u v := by
    by_contra h
    apply hu
    refine ⟨u,fun x hx => ?_⟩
    by_contra hn
    exact h ⟨x, ⟨hx.symm,hn⟩⟩
  obtain ⟨a',aa⟩ := nb a
  obtain ⟨b',bb⟩ := nb b
  let D : Finset V := {a,b}
  have aR : a'∉D := by
    simp only [D,mem_insert,mem_singleton,not_or]
    exact ⟨aa.ne.symm,fun eq => hab (eq ▸ aa.reachable)⟩
  have bR : b'∉D := by
    simp only [D,mem_insert,mem_singleton,not_or]
    exact ⟨fun eq => hab (eq ▸ bb.symm.reachable),bb.ne.symm⟩
  have hsa : Gᶜ.Reachable a a' := aa.reachable
  have hsb : ¬Gᶜ.Reachable a b' := fun h => hab (h.trans bb.symm.reachable)
  let a₀ : Remaining D := ⟨a',aR⟩
  let b₀ : Remaining D := ⟨b',bR⟩
  let : Nonempty (Remaining D) := ⟨a₀⟩
  have eab : (G.induce (Remaining D)).Adj a₀ b₀ := complement_cross G hsa hsb
  have H (v : Remaining D) : (G.induce (Remaining D)).Reachable a₀ v := by
    by_cases hx : Gᶜ.Reachable a v.val
    · have ev : (G.induce (Remaining D)).Adj b₀ v := (complement_cross G hx hsb).symm
      exact eab.reachable.trans ev.reachable
    · have ev : (G.induce (Remaining D)).Adj a₀ v := complement_cross G hsa hx
      exact ev.reachable
  have hc : (G.induce (Remaining D)).Connected :=
    SimpleGraph.Connected.mk fun u v => (H u).symm.trans (H v)
  have hd : Dominates G D := by
    intro x _
    by_cases hx : Gᶜ.Reachable a x
    · exact ⟨b,mem_insert_of_mem (mem_singleton_self _),complement_cross G hx hab⟩
    · exact ⟨a,mem_insert_self ..,(complement_cross G (Reachable.refl a) hx).symm⟩
  exact ⟨D,⟨insert_nonempty ..,hd,hc⟩,by simp [D,ne]⟩

omit [Nontrivial V] in
theorem no_universal_exact {a b : V} (hab : ¬Gᶜ.Reachable a b)
    (hu : ¬∃ u, Universal G u) : outerNumber G=2 := by
  obtain ⟨D,hd,he⟩ := witness_two G hab hu
  let A := {n : ℕ | ∃ D : Finset V, Outer G D ∧ D.card=n}
  have hw : 2∈A := ⟨D,hd,he⟩
  apply le_antisymm (Nat.sInf_le hw)
  obtain ⟨S,hS,hcard⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  have low : 2≤S.card := by
    by_contra h
    have e : S.card=1 := by have := card_pos.mpr hS.1; omega
    obtain ⟨x,ex⟩ := card_eq_one.mp e
    apply hu
    refine ⟨x,fun v hv => ?_⟩
    obtain ⟨w,hm,ad⟩ := hS.2.1 v (by simp [ex,hv])
    have eq : w=x := by simpa [ex] using hm
    exact eq ▸ ad.symm
  exact low.trans hcard.le

theorem normalized_500 (hc : G.Connected) (hp : CographBurning.Cograph G) :
    outerNumber G≤G.indepNum := by
  classical
  by_cases hu : ∃ u, Universal G u
  · obtain ⟨u,hu⟩ := hu
    obtain ⟨D,hD,_,sz⟩ := witness_with_universal G hu
    exact (Nat.sInf_le (s:={n : ℕ | ∃ D : Finset V, Outer G D ∧ D.card=n}) ⟨D,hD,rfl⟩).trans sz
  · obtain ⟨a,b,hab⟩ := CographBurning.complement_disconnected hc hp
    rw [no_universal_exact G hab hu]
    have ex : ∃ c, Gᶜ.Adj a c := by
      by_contra hn
      exact hu ⟨a,fun c hc => by
        by_contra hd
        exact hn ⟨c,⟨hc.symm,hd⟩⟩⟩
    obtain ⟨b,ab⟩ := ex
    let S : Finset V := {a,b}
    have ne : a≠b := ab.ne
    have nonadj : ¬G.Adj a b := ab.2
    have independent : G.IsIndepSet (↑S : Set V) := by
      intro u hu v hv hnq h
      change u∈S at hu
      change v∈S at hv
      simp only [S,mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact hnq rfl
      · exact nonadj h
      · exact nonadj h.symm
      · exact hnq rfl
    have ll := independent.card_le_indepNum
    simpa [S,ne] using ll

#print axioms no_universal_exact
#print axioms normalized_500

def DomOff (u : V) (D : Finset V) : Prop :=
  u∉D ∧ ∀ x, x ≠ u → x ∉ D → ∃ d∈D, G.Adj x d

noncomputable def domOffNumber (u : V) :=
  sInf {n : ℕ | ∃ D : Finset V, DomOff G u D ∧ D.card=n}

noncomputable def connectedOffChoices (u : V) : Finset (Finset V) :=
  ((univ : Finset V).erase u).powerset.filter (fun R : Finset V => (G.induce (↑R : Set V)).Connected)

noncomputable def largestConnectedOff (u : V) : ℕ :=
  (connectedOffChoices G u).sup Finset.card

omit [Nontrivial V] in
private theorem domOff_attained (u : V) :
    ∃ D : Finset V, DomOff G u D ∧ D.card=domOffNumber G u := by
  let T := (univ : Finset V).erase u
  have ht : DomOff G u T := by
    refine ⟨by simp [T],?_⟩
    intro x h hx
    exact (hx (mem_erase.mpr ⟨h,mem_univ _⟩)).elim
  exact Nat.sInf_mem (s:={n : ℕ | ∃ D : Finset V, DomOff G u D ∧ D.card=n}) ⟨_,T,ht,rfl⟩

private theorem largest_attained (u : V) :
    ∃ R∈connectedOffChoices G u, R.card=largestConnectedOff G u := by
  classical
  obtain ⟨x,hx⟩ := exists_ne u
  have con : (G.induce (↑({x}:Finset V) : Set V)).Connected := by
    let x₀ : (↑({x}:Finset V) : Set V) := ⟨x,by simp⟩
    let : Nonempty (↑({x}:Finset V) : Set V) := ⟨x₀⟩
    apply SimpleGraph.Connected.mk
    intro y z
    have e : y=z := Subtype.ext (by
      have hy : y.val=x := mem_singleton.mp y.2
      have hz : z.val=x := mem_singleton.mp z.2
      exact hy.trans hz.symm)
    rw [e]
  have hxv : ({x}:Finset V)∈connectedOffChoices G u :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_erase.mpr ⟨hx,mem_univ _⟩)),con⟩
  obtain ⟨R,hR,hm⟩ := Finset.exists_max_image (connectedOffChoices G u) Finset.card ⟨_,hxv⟩
  exact ⟨R,hR,le_antisymm (Finset.le_sup hR) (Finset.sup_le hm)⟩

omit [Nontrivial V] in
private theorem remaining_complement (R : Finset V) :
    Remaining ((univ : Finset V) \ R) = (↑R : Set V) := by
  ext x
  simp [Remaining]

/-- If a graph has a universal vertex, its outer-connected domination number
is determined exactly by ordinary domination after removing that vertex and
the largest connected piece that can remain if the universal vertex is used. -/
theorem exact_with_universal (u : V) (hu : Universal G u) :
    outerNumber G = min (domOffNumber G u) (Fintype.card V-largestConnectedOff G u) := by
  classical
  let A := {n : ℕ | ∃ D : Finset V, Outer G D ∧ D.card=n}
  obtain ⟨D,hD,dc⟩ := domOff_attained G u
  have hDN : D.Nonempty := by
    obtain ⟨v,hv⟩ := exists_ne u
    by_cases h : v∈D
    · exact ⟨v,h⟩
    · obtain ⟨z,hz,_⟩ := hD.2 v hv h
      exact ⟨z,hz⟩
  have DO : Outer G D := by
    refine ⟨hDN,?_,remaining_connected G hD.1 (fun v _ hv => hu v hv)⟩
    intro x hx
    by_cases h : x=u
    · subst x
      obtain ⟨v,hv⟩ := hDN
      exact ⟨v,hv,hu v (fun h => hD.1 (h ▸ hv))⟩
    · exact hD.2 x h hx
  have hA : domOffNumber G u ∈ A := ⟨D,DO,dc⟩
  obtain ⟨R,hR,rc⟩ := largest_attained G u
  obtain ⟨rsub,rcon⟩ := mem_filter.mp hR
  let U := (univ : Finset V) \ R
  have u_in : u∈U := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    exact (mem_erase.mp ((mem_powerset.mp rsub) h)).1 rfl
  have UO : Outer G U := by
    refine ⟨⟨u,u_in⟩,?_,?_⟩
    · intro x hx
      exact ⟨u,u_in,(hu x (fun e => hx (e ▸ u_in))).symm⟩
    · change (G.induce (Remaining (univ \ R))).Connected
      rw [remaining_complement]
      exact rcon
  have UCard : U.card=Fintype.card V-largestConnectedOff G u := by
    change (univ \ R).card=_
    rw [card_sdiff_of_subset (subset_univ R),card_univ,rc]
  have hB : Fintype.card V-largestConnectedOff G u ∈ A := ⟨U,UO,UCard⟩
  apply le_antisymm
  · exact le_min (Nat.sInf_le hA) (Nat.sInf_le hB)
  obtain ⟨S,hS,sc⟩ := Nat.sInf_mem (s:=A) ⟨_,hA⟩
  by_cases huS : u∈S
  · let Q := (univ : Finset V) \ S
    have hQsub : Q⊆univ.erase u := by
      intro q hq
      have h := mem_sdiff.mp hq
      exact mem_erase.mpr ⟨fun e => h.2 (e ▸ huS),h.1⟩
    have hQcon : (G.induce (↑Q : Set V)).Connected := by
      have eq : Remaining S=(↑Q : Set V) := by ext x; simp [Remaining,Q]
      rw [← eq]
      exact hS.2.2
    have hQc : Q.card≤largestConnectedOff G u := by
      change Q.card≤(connectedOffChoices G u).sup Finset.card
      apply Finset.le_sup
      exact mem_filter.mpr ⟨mem_powerset.mpr hQsub,hQcon⟩
    have hSum : Q.card+S.card=Fintype.card V := by
      rw [← card_univ]
      exact card_sdiff_add_card_eq_card (subset_univ S)
    have k : Fintype.card V-largestConnectedOff G u≤S.card := by omega
    exact (min_le_right _ _).trans (k.trans sc.le)
  · have hs : DomOff G u S := ⟨huS,fun x _ hx => hS.2.1 x hx⟩
    have hBase : domOffNumber G u≤S.card :=
      Nat.sInf_le (s:={n : ℕ | ∃ D : Finset V, DomOff G u D ∧ D.card=n}) ⟨S,hs,rfl⟩
    exact (min_le_left _ _).trans (hBase.trans sc.le)

#print axioms exact_with_universal

variable [DecidableRel G.Adj]

def Annihilates (S : Finset V) : Prop :=
  (∑ x∈S,G.degree x)≤G.edgeFinset.card

noncomputable def annihilation : ℕ :=
  (univ : Finset V).powerset.filter (Annihilates G) |>.sup Finset.card

omit [Nontrivial V] in
private theorem join_size_bound {a b : V} (hab : ¬Gᶜ.Reachable a b) :
    (Fintype.card V-G.maxDegree)*G.maxDegree≤G.edgeFinset.card ∧ 0 < G.maxDegree := by
  classical
  let A := univ.filter fun v => Gᶜ.Reachable a v
  let B := (univ : Finset V) \ A
  have aA : a∈A := mem_filter.mpr ⟨mem_univ _,Reachable.refl a⟩
  have bB : b∈B := mem_sdiff.mpr ⟨mem_univ _,fun h => hab (mem_filter.mp h).2⟩
  have edgeCross {x y : V} (hx : x∈A) (hy : y∈B) : G.Adj x y :=
    complement_cross G (mem_filter.mp hx).2 (fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  have a_le : A.card≤G.maxDegree := by
    have h : A⊆G.neighborFinset b := by
      intro x hx
      exact (G.mem_neighborFinset _ _).mpr (edgeCross hx bB).symm
    exact (card_le_card h).trans (G.degree_le_maxDegree b)
  have b_le : B.card≤G.maxDegree := by
    have h : B⊆G.neighborFinset a := by
      intro x hx
      exact (G.mem_neighborFinset _ _).mpr (edgeCross aA hx)
    exact (card_le_card h).trans (G.degree_le_maxDegree a)
  have decomp : B.card+A.card=Fintype.card V := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ A)
  let f (z : A × B) : G.edgeFinset :=
    ⟨s(z.1.val,z.2.val),G.mem_edgeFinset.mpr (edgeCross z.1.2 z.2.2)⟩
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    have e : s(x.val,y.val)=s(u.val,v.val) := congrArg Subtype.val h
    have m₁ : x.val∈s(u.val,v.val) := e ▸ Sym2.mem_mk_left _ _
    have m₂ : y.val∈s(u.val,v.val) := e ▸ Sym2.mem_mk_right _ _
    have eq₁ : x.val=u.val := by
      rcases Sym2.mem_iff.mp m₁ with q|q
      · exact q
      · exact ((mem_sdiff.mp v.2).2 (q ▸ x.2)).elim
    have eq₂ : y.val=v.val := by
      rcases Sym2.mem_iff.mp m₂ with q|q
      · exact ((mem_sdiff.mp y.2).2 (q.symm ▸ u.2)).elim
      · exact q
    exact Prod.ext (Subtype.ext eq₁) (Subtype.ext eq₂)
  have budget : A.card*B.card≤G.edgeFinset.card := by
    simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj
  let : Nonempty V := ⟨a⟩
  have dbound := G.maxDegree_lt_card_verts.le
  let Δ := G.maxDegree
  let z := Fintype.card V-Δ
  have az : z≤A.card := by dsimp [z,Δ] at *; omega
  have bz : z≤B.card := by dsimp [z,Δ] at *; omega
  have sum : A.card+B.card=z+Δ := by dsimp [z,Δ] at *; omega
  have eq₁ : A.card = z+(A.card-z) := by omega
  have eq₂ : B.card = z+(B.card-z) := by omega
  have eq₃ : Δ = z+(A.card-z)+(B.card-z) := by omega
  have algebra : A.card*B.card=z*Δ+(A.card-z)*(B.card-z) := by
    conv_lhs => rw [eq₁,eq₂]
    conv_rhs => lhs; rhs; rw [eq₃]
    ring
  have major : z*Δ≤A.card*B.card := by omega
  refine ⟨major.trans budget,?_⟩
  have hpos : 0 < A.card := card_pos.mpr ⟨a,aA⟩
  omega

omit [Nontrivial V] in
/-- The connected cograph inequality only needs the complement to be disconnected. -/
theorem annihilation_join_bound {a b : V} (hab : ¬Gᶜ.Reachable a b) :
    annihilation G≤G.maxDegree := by
  classical
  have ⟨edgeLower,hdpos⟩ := join_size_bound G hab
  unfold annihilation
  apply Finset.sup_le
  intro S hs
  have hh : (∑ x∈S,G.degree x)≤G.edgeFinset.card := (mem_filter.mp hs).2
  let U := (univ : Finset V) \ S
  have usum : (∑ x∈U,G.degree x)+(∑ x∈S,G.degree x)=2*G.edgeFinset.card := by
    rw [sum_sdiff (subset_univ S)]
    exact G.sum_degrees_eq_twice_card_edges
  have bound : (∑ x∈U,G.degree x)≤U.card*G.maxDegree := by
    calc _ ≤ ∑ _x∈U,G.maxDegree := sum_le_sum fun x _ => G.degree_le_maxDegree x
      _ = _ := by simp
  have hcard : U.card+S.card=Fintype.card V := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ S)
  have middle : G.edgeFinset.card≤U.card*G.maxDegree := by omega
  have le : Fintype.card V-G.maxDegree≤U.card :=
    Nat.le_of_mul_le_mul_right (edgeLower.trans middle) hdpos
  omega

theorem normalized_509 (hc : G.Connected) (hp : CographBurning.Cograph G) :
    annihilation G≤G.maxDegree := by
  obtain ⟨a,b,hab⟩ := CographBurning.complement_disconnected hc hp
  exact annihilation_join_bound G hab

#print axioms annihilation_join_bound
#print axioms normalized_509

def TriangleFree : Prop := ∀ u v w, G.Adj u v → G.Adj u w → ¬G.Adj v w
def Bipartite : Prop := ∃ c : V→Bool, ∀ {u v}, G.Adj u v → c u ≠ c v

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
theorem bipartite_triangle_free (h : Bipartite G) : TriangleFree G := by
  obtain ⟨c,hc⟩ := h
  intro u v w uv uw vw
  have a := hc uv
  have b := hc uw
  have d := hc vw
  cases h₁ : c u <;> cases h₂ : c v <;> cases h₃ : c w <;> simp_all

omit [DecidableEq V] [Nontrivial V] in
private theorem edge_two_ends_adj {e : Sym2 V} (he : e∈G.edgeFinset)
    {x y : V} (hx : x∈e) (hy : y∈e) (hxy : x≠y) : G.Adj x y := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have e := G.mem_edgeFinset.mp he
    rcases Sym2.mem_iff.mp hx with hx|hx <;> rcases Sym2.mem_iff.mp hy with hy|hy
    · exact (hxy (hx.trans hy.symm)).elim
    · rwa [hx,hy]
    · rw [hx,hy]
      exact e.symm
    · exact (hxy (hx.trans hy.symm)).elim

omit [Nontrivial V] in
theorem independent_annihilates (S : Finset V) (hs : G.IsIndepSet (↑S : Set V)) :
    Annihilates G S := by
  classical
  have H : (↑S : Set V).PairwiseDisjoint (fun v => G.incidenceFinset v) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro e he hf
    have H₁ := (G.mem_incidenceFinset x e).mp he
    have H₂ := (G.mem_incidenceFinset y e).mp hf
    have edge : e∈G.edgeFinset := G.incidenceFinset_subset x he
    exact hs hx hy hxy (edge_two_ends_adj G edge H₁.2 H₂.2 hxy)
  have sub : S.biUnion (fun v => G.incidenceFinset v) ⊆G.edgeFinset := by
    intro e he
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp he
    exact G.incidenceFinset_subset x hx
  have hc := card_le_card sub
  rw [card_biUnion H] at hc
  simpa only [Annihilates,G.card_incidenceFinset_eq_degree] using hc

/-- This lower bound does not require cographs or bipartiteness. -/
theorem annihilation_lower_triangle_free (h : TriangleFree G) :
    G.maxDegree≤annihilation G := by
  classical
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  let S := G.neighborFinset v
  have ind : G.IsIndepSet (↑S : Set V) := by
    intro x hx y hy _ hxy
    exact h v x y ((G.mem_neighborFinset _ _).mp hx) ((G.mem_neighborFinset _ _).mp hy) hxy
  have ha := independent_annihilates G S ind
  rw [hv]
  exact Finset.le_sup (f:=Finset.card)
    (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S),ha⟩)

theorem normalized_510 (h : Bipartite G) : G.maxDegree≤annihilation G :=
  annihilation_lower_triangle_free G (bipartite_triangle_free G h)

theorem connected_trianglefree_cograph_annihilation (h : TriangleFree G)
    (hc : G.Connected) (hp : CographBurning.Cograph G) :
    annihilation G=G.maxDegree :=
  le_antisymm (normalized_509 G hc hp) (annihilation_lower_triangle_free G h)

def EdgeCover (E : Finset (Sym2 V)) : Prop :=
  E⊆G.edgeFinset ∧ ∀ x, ∃ e∈E, x∈e

noncomputable def edgeCoverNumber :=
  sInf {n : ℕ | ∃ E : Finset (Sym2 V), EdgeCover G E ∧ E.card=n}

/-- A cover of an independent neighborhood must use distinct edges for
all its vertices. In particular every cover in a triangle-free graph has
at least the maximum degree. -/
theorem trianglefree_edge_cover_lower (h : TriangleFree G) (E : Finset (Sym2 V))
    (hE : EdgeCover G E) : G.maxDegree≤E.card := by
  classical
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  let S := G.neighborFinset v
  have cover (x : S) : ∃ e∈E, x.val∈e := hE.2 x.val
  choose e he hx using cover
  let f (x : S) : E := ⟨e x,he x⟩
  have inj : Function.Injective f := by
    intro x y heq
    by_contra hn
    have diff : x.val≠y.val := fun eq => hn (Subtype.ext eq)
    have eq : e x=e y := congrArg Subtype.val heq
    have adj := edge_two_ends_adj G (hE.1 (he x)) (hx x) (eq.symm ▸ hx y) diff
    exact h v x.val y.val ((G.mem_neighborFinset _ _).mp x.2)
      ((G.mem_neighborFinset _ _).mp y.2) adj
  rw [hv]
  exact (by simpa using Fintype.card_le_of_injective f inj : S.card ≤ E.card)

theorem normalized_511 (h : Bipartite G) (hn : ∃ E, EdgeCover G E) :
    G.maxDegree≤edgeCoverNumber G := by
  obtain ⟨D,hD⟩ := hn
  obtain ⟨E,hE,hC⟩ := Nat.sInf_mem (s:={n : ℕ | ∃ E : Finset (Sym2 V),EdgeCover G E ∧ E.card=n})
    ⟨_,D,hD,rfl⟩
  exact (trianglefree_edge_cover_lower G (bipartite_triangle_free G h) E hE).trans hC.le

#print axioms normalized_510
#print axioms normalized_511
#print axioms connected_trianglefree_cograph_annihilation

omit [Nontrivial V] in
private theorem edge_cover_from_ordered_join (A B : Finset V) (hne : B.Nonempty)
    (hcover : ∀ x, x∈A ∨ x∈B)
    (hcross : ∀ x∈A, ∀ y∈B, G.Adj x y) (hle : B.card≤A.card) :
    ∃ E, EdgeCover G E ∧ E.card≤A.card := by
  classical
  obtain ⟨R,sub,sz⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨b,hb⟩ := hne
  let e : R ≃ B := Fintype.equivOfCardEq (by simpa using sz)
  let f (x : A) : B := if h : x.val∈R then e ⟨x.val,h⟩ else ⟨b,hb⟩
  have surj : Function.Surjective f := by
    intro x
    let y := e.symm x
    refine ⟨⟨y.val,sub y.2⟩,?_⟩
    change (if h : y.val∈R then e ⟨y.val,h⟩ else ⟨b,hb⟩)=x
    rw [dif_pos y.2]
    exact e.apply_symm_apply x
  let g (x : A) := s(x.val,(f x).val)
  let E := (univ : Finset A).image g
  refine ⟨E,⟨?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact G.mem_edgeFinset.mpr (hcross _ x.2 _ (f x).2)
  · intro v
    rcases hcover v with hv|hv
    · let x : A := ⟨v,hv⟩
      exact ⟨g x,mem_image_of_mem _ (mem_univ _),Sym2.mem_mk_left _ _⟩
    · obtain ⟨x,hx⟩ := surj ⟨v,hv⟩
      refine ⟨g x,mem_image_of_mem _ (mem_univ _),?_⟩
      change v∈s(x.val,(f x).val)
      rw [hx]
      exact Sym2.mem_mk_right _ _
  · have he : E.card ≤ (univ : Finset A).card := card_image_le
    simpa using he

theorem connected_trianglefree_cograph_edge_cover (h : TriangleFree G)
    (hc : G.Connected) (hp : CographBurning.Cograph G) :
    edgeCoverNumber G=G.maxDegree := by
  classical
  obtain ⟨a,b,hab⟩ := CographBurning.complement_disconnected hc hp
  let A := univ.filter fun v => Gᶜ.Reachable a v
  let B := (univ : Finset V) \ A
  have aA : a∈A := mem_filter.mpr ⟨mem_univ _,Reachable.refl a⟩
  have bB : b∈B := mem_sdiff.mpr ⟨mem_univ _,fun h => hab (mem_filter.mp h).2⟩
  have cross (u) (hu : u∈A) (v) (hv : v∈B) : G.Adj u v :=
    complement_cross G (mem_filter.mp hu).2 (fun hh => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,hh⟩))
  have complete (v) : v∈A ∨ v∈B := by
    by_cases h : v∈A
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have a_le : A.card≤G.maxDegree := by
    have H : A⊆G.neighborFinset b := fun u hu => (G.mem_neighborFinset _ _).mpr (cross u hu b bB).symm
    exact (card_le_card H).trans (G.degree_le_maxDegree b)
  have b_le : B.card≤G.maxDegree := by
    have H : B⊆G.neighborFinset a := fun v hv => (G.mem_neighborFinset _ _).mpr (cross a aA v hv)
    exact (card_le_card H).trans (G.degree_le_maxDegree a)
  have ex : ∃ E, EdgeCover G E ∧ E.card≤G.maxDegree := by
    rcases le_total B.card A.card with h|h
    · obtain ⟨E,hE,he⟩ := edge_cover_from_ordered_join G A B ⟨b,bB⟩ complete cross h
      exact ⟨E,hE,he.trans a_le⟩
    · obtain ⟨E,hE,he⟩ := edge_cover_from_ordered_join G B A ⟨a,aA⟩
        (fun v => (complete v).symm) (fun u hu v hv => (cross v hv u hu).symm) h
      exact ⟨E,hE,he.trans b_le⟩
  obtain ⟨D,hD,dc⟩ := ex
  have low : edgeCoverNumber G≤D.card :=
    Nat.sInf_le (s:={n : ℕ | ∃ E : Finset (Sym2 V),EdgeCover G E ∧ E.card=n}) ⟨D,hD,rfl⟩
  apply le_antisymm (low.trans dc)
  obtain ⟨E,hE,ec⟩ := Nat.sInf_mem (s:={n : ℕ | ∃ E : Finset (Sym2 V),EdgeCover G E ∧ E.card=n})
    ⟨_,D,hD,rfl⟩
  exact (trianglefree_edge_cover_lower G h E hE).trans ec.le

#print axioms connected_trianglefree_cograph_edge_cover
end CographOuterConnected
