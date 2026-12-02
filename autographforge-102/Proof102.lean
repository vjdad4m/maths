import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CographIndependent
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

private theorem reach_consequence {V : Type*} {H : SimpleGraph V} {a b : V}
    (h : ¬ Hᶜ.Reachable a b) : H.Adj a b := by
  classical
  by_contra hn
  have ne : a≠b := fun e => h (e ▸ .rfl)
  exact h ((show Hᶜ.Adj a b from ⟨ne,hn⟩).reachable)

def UniversalVertex {V : Type*} (H : SimpleGraph V) (x : V) : Prop :=
  ∀ y, x≠y → H.Adj x y

def DomSet {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v∈S ∨ ∃ u∈S, H.Adj u v

noncomputable def domination {V : Type*} [DecidableEq V] (H : SimpleGraph V) : ℕ :=
  sInf {s | ∃ S : Finset V, S.card=s ∧ DomSet H S}

noncomputable def componentCount {V : Type*} (H : SimpleGraph V) : ℕ :=
  Nat.card H.ConnectedComponent

end CographIndependent

namespace CographIndependent
open Finset SimpleGraph

/-- Literal exclusion of induced cycle embeddings at every length at least four. -/
def Chordal {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ n : ℕ, IsEmpty (SimpleGraph.cycleGraph (n+4) ↪g H)

private theorem induced_square {V : Type*} {H : SimpleGraph V}
    {a b c d : V} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hac : ¬H.Adj a c) (hbd : ¬H.Adj b d) (eac : a≠c) (ebd : b≠d) :
    Nonempty (cycleGraph 4 ↪g H) := by
  let f (i : Fin 4) := if i=0 then a else if i=1 then b else if i=2 then c else d
  have inv : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [f] at *
    all_goals
      first
      | exact hab.ne e
      | exact hab.ne e.symm
      | exact hbc.ne e
      | exact hbc.ne e.symm
      | exact hcd.ne e
      | exact hcd.ne e.symm
      | exact hda.ne e
      | exact hda.ne e.symm
      | exact eac e
      | exact eac e.symm
      | exact ebd e
      | exact ebd e.symm
  have table : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔ (i.val+j.val)%2=1 := by
    decide +kernel
  refine ⟨{ toEmbedding := ⟨f,inv⟩, map_rel_iff' := ?_ }⟩
  intro i j
  change H.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j
  rw [table]
  have hca : ¬H.Adj c a := fun h => hac h.symm
  have hdb : ¬H.Adj d b := fun h => hbd h.symm
  fin_cases i <;> fin_cases j <;> simp [f,hab,hab.symm,hbc,hbc.symm,hcd,hcd.symm,hda,hda.symm,hac,hbd,hca,hdb]

/-- Every nonempty connected chordal cograph has a universal vertex. -/
theorem connected_chordal_cograph_universal
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (hc : H.Connected) (hp : Cograph H) (hch : Chordal H) :
    ∃ x, UniversalVertex H x := by
  by_contra! h
  obtain ⟨a⟩ := hc.nonempty
  have missing (x : V) : ∃ y, x≠y ∧ ¬H.Adj x y := by
    have hh := h x
    unfold UniversalVertex at hh
    push Not at hh
    exact hh
  obtain ⟨u,hu,hu'⟩ := missing a
  let _ : Nontrivial V := ⟨⟨a,u,hu⟩⟩
  obtain ⟨p,q,hn⟩ := complement_disconnected hc hp
  obtain ⟨p',hp',hp''⟩ := missing p
  obtain ⟨q',hq',hq''⟩ := missing q
  have hpr : Hᶜ.Reachable p p' := (show Hᶜ.Adj p p' from ⟨hp',hp''⟩).reachable
  have hqr : Hᶜ.Reachable q q' := (show Hᶜ.Adj q q' from ⟨hq',hq''⟩).reachable
  have h1 : H.Adj p q := reach_consequence hn
  have h2 : H.Adj q p' := reach_consequence (fun h => hn (hpr.trans h.symm))
  have h3 : H.Adj p' q' := reach_consequence (fun h => hn (hpr.trans (h.trans hqr.symm)))
  have h4 : H.Adj q' p := reach_consequence (fun h => hn (h.symm.trans hqr.symm))
  obtain ⟨f⟩ := induced_square h1 h2 h3 h4 hp'' hq'' hp' hq'
  exact (hch 0).false f

private theorem component_universal
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (hp : Cograph H) (hch : Chordal H) (C : H.ConnectedComponent) :
    ∃ x : V, x∈C ∧ ∀ y∈C, x≠y → H.Adj x y := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hc : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  have hpc : Cograph C.toSimpleGraph := fun a b c d ab bc cd ac bd => hp a b c d ab bc cd ac bd
  have hh : Chordal C.toSimpleGraph := by
    intro n
    constructor
    intro f
    exact (hch n).false (f.trans (SimpleGraph.Embedding.induce C.supp))
  obtain ⟨x,hx⟩ := connected_chordal_cograph_universal hc hpc hh
  exact ⟨x,x.2,fun y hy h => hx ⟨y,hy⟩ (fun e => h (congrArg Subtype.val e))⟩

def Independent {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x∈S, ∀ y∈S, ¬H.Adj x y

noncomputable def independentDomination {V : Type*} [DecidableEq V] (H : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V, S.card=n ∧ DomSet H S ∧ Independent H S}

private theorem domination_lower_count {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} (hs : DomSet H S) :
    componentCount H ≤ S.card := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have chooseOne (C : H.ConnectedComponent) : ∃ a : S, H.connectedComponentMk a=C := by
    obtain ⟨x,hx⟩ := C.connected_toSimpleGraph.nonempty
    rcases hs x with h|⟨a,ha,adj⟩
    · exact ⟨⟨x,h⟩,hx⟩
    · exact ⟨⟨a,ha⟩,(ConnectedComponent.connectedComponentMk_eq_of_adj adj).trans hx⟩
  choose a ha using chooseOne
  have inj : Function.Injective a := by
    intro C D e
    exact (ha C).symm.trans (e ▸ ha D)
  simpa [componentCount,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective a inj

/-- Exact normalized row 102: the two domination numbers both equal the
number of connected components, including singleton components. -/
theorem chordal_cograph_domination_eq_independent_domination
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (hp : Cograph H) (hch : Chordal H) :
    domination H=componentCount H ∧ independentDomination H=componentCount H := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  choose a ha hadj using fun C => component_universal hp hch C
  let S := univ.image a
  have hs : DomSet H S := by
    intro v
    let C := H.connectedComponentMk v
    have hv : v∈C := ConnectedComponent.connectedComponentMk_mem
    have haS : a C∈S := mem_image.mpr ⟨C,mem_univ _,rfl⟩
    by_cases h : a C=v
    · exact Or.inl (h ▸ haS)
    · exact Or.inr ⟨a C,haS,hadj C v hv h⟩
  have hi : Independent H S := by
    intro x hx y hy had
    obtain ⟨C,_,rfl⟩ := mem_image.mp hx
    obtain ⟨D,_,rfl⟩ := mem_image.mp hy
    have he : C=D := (ha C).symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj had).trans (ha D))
    subst D
    exact had.ne rfl
  have card : S.card ≤ componentCount H := by
    simpa [S,componentCount,Nat.card_eq_fintype_card] using
      (card_image_le (s:=univ) (f:=a))
  let D : Set ℕ := {n | ∃ T : Finset V, T.card=n ∧ DomSet H T}
  let I : Set ℕ := {n | ∃ T : Finset V, T.card=n ∧ DomSet H T ∧ Independent H T}
  have hwD : S.card∈D := ⟨S,rfl,hs⟩
  have hwI : S.card∈I := ⟨S,rfl,hs,hi⟩
  obtain ⟨U,hU,hUD⟩ := Nat.sInf_mem (s:=D) ⟨S.card,hwD⟩
  obtain ⟨W,hW,hWD,_⟩ := Nat.sInf_mem (s:=I) ⟨S.card,hwI⟩
  change U.card=domination H at hU
  change W.card=independentDomination H at hW
  constructor
  · exact le_antisymm ((Nat.sInf_le hwD).trans card) (hU ▸ domination_lower_count hUD)
  · exact le_antisymm ((Nat.sInf_le hwI).trans card) (hW ▸ domination_lower_count hWD)

/-- Literal invariant equality of normalized row 102. -/
theorem normalized_102 {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (hp : Cograph H) (hch : Chordal H) :
    domination H=independentDomination H := by
  obtain ⟨hd,hi⟩ := chordal_cograph_domination_eq_independent_domination hp hch
  exact hd.trans hi.symm

#print axioms normalized_102
#print axioms connected_chordal_cograph_universal
#print axioms chordal_cograph_domination_eq_independent_domination
end CographIndependent
