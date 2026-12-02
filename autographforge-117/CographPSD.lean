import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat

namespace CographPSD
open Finset SimpleGraph
open scoped Classical

variable {V : Type*}

def Cograph (H : SimpleGraph V) : Prop :=
  ∀ a b c d : V, H.Adj a b → H.Adj b c → H.Adj c d →
    ¬H.Adj a c → ¬H.Adj b d → H.Adj a d

private def restr (H : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj a b := a∈U ∧ b∈U ∧ H.Adj a b
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.2.2⟩

/-- PSD color change. A colored parent has exactly one neighbor in the
uncolored component of its target. The finset U lists uncolored vertices. -/
def CanForce (H : SimpleGraph V) (U : Finset V) (parent target : V) : Prop :=
  parent∉U ∧ target∈U ∧ H.Adj parent target ∧
    ∀ w∈U, (restr H U).Reachable target w → H.Adj parent w → w=target

inductive Trace [DecidableEq V] (H : SimpleGraph V) : Finset V→Prop
  | done : Trace H ∅
  | step {U : Finset V} {parent target : V} (h : CanForce H U parent target)
      (rest : Trace H (U.erase target)) : Trace H U

def Independent (H : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ u∈U,∀ v∈U,¬H.Adj u v

private def Anti (H : SimpleGraph V) (L U : Finset V) : Prop :=
  ∀ a∈L,∀ b∈U,¬H.Adj a b

private def NoIsolatedIn (H : SimpleGraph V) (L : Finset V) : Prop :=
  ∀ a∈L,∃ b,H.Adj a b

private theorem indep_insert [DecidableEq V] {H : SimpleGraph V} {L : Finset V}
    (h : Independent H L) {x : V} (hx : ∀ w∈L,¬ H.Adj x w) :
    Independent H (insert x L) := by
  intro u hu v hv
  rcases mem_insert.mp hu with eu|hu'
  · subst u
    rcases mem_insert.mp hv with ev|hv'
    · subst v
      exact H.loopless.irrefl _
    · exact hx _ hv'
  · rcases mem_insert.mp hv with ev|hv'
    · subst v
      exact fun he => hx _ hu' he.symm
    · exact h _ hu' _ hv'

/-- The nontrivial local substitution: when u has an uncolored neighbor x,
the PSD parent p of u has no other uncolored neighbor, even in a different
uncolored component. Otherwise x-u-p-v would be an induced P4. -/
private theorem parent_no_other {H : SimpleGraph V} {U : Finset V} {p u : V}
    (hc : Cograph H) (force : CanForce H U p u)
    {x : V} (hx : x∈U) (hux : H.Adj u x) :
    ∀ w ∈ U, w≠u → ¬H.Adj p w := by
  intro w hw hne hpw
  have hrx : (restr H U).Reachable u x :=
    (show (restr H U).Adj u x from ⟨force.2.1,hx,hux⟩).reachable
  have hpx : ¬ H.Adj p x := fun h => hux.ne (force.2.2.2 x hx hrx h).symm
  have hur : ¬ (restr H U).Reachable u w := fun h => hne (force.2.2.2 w hw h hpw)
  have huw : ¬H.Adj u w := fun h => hur
    ((show (restr H U).Adj u w from ⟨force.2.1,hw,h⟩).reachable)
  have hxw : ¬H.Adj x w := fun h => hur
    (hrx.trans ((show (restr H U).Adj x w from ⟨hx,hw,h⟩).reachable))
  exact hxw (hc x u p w hux.symm force.2.2.1.symm hpw (fun h => hpx h.symm) huw)

private theorem parent_no_locked {H : SimpleGraph V} {L U : Finset V} {p u : V}
    (hc : Cograph H) (force : CanForce H U p u) (anti : Anti H L U)
    {x : V} (hx : x∈U) (hux : H.Adj u x) :
    ∀ w∈L, ¬H.Adj p w := by
  intro w hw h
  have hrx : (restr H U).Reachable u x :=
    (show (restr H U).Adj u x from ⟨force.2.1,hx,hux⟩).reachable
  have hpx : ¬ H.Adj p x := fun h => hux.ne (force.2.2.2 x hx hrx h).symm
  exact anti w hw x hx (hc x u p w hux.symm force.2.2.1.symm h
    (fun h => hpx h.symm) (fun h => anti w hw u force.2.1 h.symm)).symm

/-- Turn every successful forcing trace into an independent set with one
vertex per initial uncolored vertex. Lock a singleton target as itself;
otherwise lock its colored parent instead. -/
theorem independent_from_psd [DecidableEq V] {H : SimpleGraph V}
    (hc : Cograph H) {U : Finset V} (trace : Trace H U)
    (L : Finset V) (hind : Independent H L) (hd : Disjoint L U) (ha : Anti H L U)
    (hiso : NoIsolatedIn H L) :
    ∃ J : Finset V, Independent H J ∧ J.card=L.card+U.card ∧ NoIsolatedIn H J := by
  classical
  induction trace generalizing L with
  | done => exact ⟨L,hind,by simp,hiso⟩
  | @step U p u h step ih =>
    by_cases has : ∃ x∈U,H.Adj u x
    · obtain ⟨x,hx,hux⟩ := has
      have pn : p∉L := fun hp => ha p hp u h.2.1 h.2.2.1
      have hL := parent_no_locked hc h ha hx hux
      have hU := parent_no_other hc h hx hux
      have hdis : Disjoint (insert p L) (U.erase u) := by
        apply Finset.disjoint_left.mpr
        intro y h1 h2
        rcases mem_insert.mp h1 with rfl|h1
        · exact h.1 (mem_of_mem_erase h2)
        · exact Finset.disjoint_left.mp hd h1 (mem_of_mem_erase h2)
      have anti : Anti H (insert p L) (U.erase u) := by
        intro a haa b hbb
        rcases mem_insert.mp haa with rfl|haa
        · exact hU b (mem_of_mem_erase hbb) (ne_of_mem_erase hbb)
        · exact ha a haa b (mem_of_mem_erase hbb)
      have hn : NoIsolatedIn H (insert p L) := by
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨u,h.2.2.1⟩
        · exact hiso z hz
      obtain ⟨J,hJ,hC,hnJ⟩ := ih (insert p L) (indep_insert hind hL) hdis anti hn
      refine ⟨J,hJ,?_,hnJ⟩
      rw [hC,card_insert_of_notMem pn,card_erase_of_mem h.2.1]
      have hp := card_pos.mpr ⟨u,h.2.1⟩
      omega
    · have un : u∉L := fun hu => Finset.disjoint_left.mp hd hu h.2.1
      have no : ∀ x∈U, ¬H.Adj u x := fun x hx h => has ⟨x,hx,h⟩
      have hL : ∀ w∈L, ¬H.Adj u w := fun w hw he => ha w hw u h.2.1 he.symm
      have hdis : Disjoint (insert u L) (U.erase u) := by
        apply Finset.disjoint_left.mpr
        intro y h1 h2
        rcases mem_insert.mp h1 with rfl|h1
        · exact (ne_of_mem_erase h2) rfl
        · exact Finset.disjoint_left.mp hd h1 (mem_of_mem_erase h2)
      have anti : Anti H (insert u L) (U.erase u) := by
        intro a haa b hbb
        rcases mem_insert.mp haa with rfl|haa
        · exact no b (mem_of_mem_erase hbb)
        · exact ha a haa b (mem_of_mem_erase hbb)
      have hn : NoIsolatedIn H (insert u L) := by
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨p,h.2.2.1.symm⟩
        · exact hiso z hz
      obtain ⟨J,hJ,hC,hnJ⟩ := ih (insert u L) (indep_insert hind hL) hdis anti hn
      refine ⟨J,hJ,?_,hnJ⟩
      rw [hC,card_insert_of_notMem un,card_erase_of_mem h.2.1]
      have hp := card_pos.mpr ⟨u,h.2.1⟩
      omega

def VertexCover (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v,H.Adj u v → u∈S ∨ v∈S

noncomputable def coverNumber (H : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V,S.card=n ∧ VertexCover H S}

noncomputable def psdNumber [Fintype V] [DecidableEq V] (H : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V,S.card=n ∧ Trace H (univ\S)}

private theorem complement_independent_cover [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {J : Finset V} (hJ : Independent H J) :
    VertexCover H (univ\J) := by
  intro u v ha
  by_cases hu : u∈J
  · exact Or.inr (mem_sdiff.mpr ⟨mem_univ _,fun hv => hJ u hu v hv ha⟩)
  · exact Or.inl (mem_sdiff.mpr ⟨mem_univ _,hu⟩)

/-- Exact normalized AutoGraphForge row 117, even with isolates. -/
theorem normalized_117 [Fintype V] [DecidableEq V] {H : SimpleGraph V} (hc : Cograph H) :
    coverNumber H ≤ psdNumber H := by
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ Trace H (univ\S)}
  have w : (univ : Finset V).card∈A := ⟨univ,rfl,by rw [sdiff_self]; exact .done⟩
  obtain ⟨S,hS,hT⟩ := Nat.sInf_mem (s:=A) ⟨_,w⟩
  change S.card=psdNumber H at hS
  obtain ⟨J,hJ,he,_⟩ := independent_from_psd hc hT ∅
    (by simp [Independent]) (by simp) (by simp [Anti]) (by simp [NoIsolatedIn])
  have Hcard : (univ\J).card=S.card := by
    simp only [card_empty,zero_add,card_sdiff_of_subset (subset_univ _),card_univ] at he ⊢
    have := card_le_univ S
    omega
  have hu : coverNumber H≤(univ\J).card := Nat.sInf_le
    (s:={n | ∃ S : Finset V,S.card=n ∧ VertexCover H S}) ⟨_,rfl,complement_independent_cover hJ⟩
  rwa [Hcard,hS] at hu

#print axioms independent_from_psd
#print axioms normalized_117
end CographPSD

namespace CographPSD
open Finset SimpleGraph
open scoped Classical

private theorem trace_of_independent [DecidableEq V] {H : SimpleGraph V} (U : Finset V)
    (hi : Independent H U) (hne : ∀u∈U,∃ v,H.Adj u v) : Trace H U := by
  by_cases hn : U.Nonempty
  · obtain ⟨u,hu⟩ := hn
    obtain ⟨v,hv⟩ := hne u hu
    have vn : v∉U := fun hvU => hi u hu v hvU hv
    have force : CanForce H U v u := by
      refine ⟨vn,hu,hv.symm,?_⟩
      intro w hw hr _
      obtain ⟨path⟩ := hr
      cases path with
      | nil => rfl
      | cons h _ => exact (hi _ h.1 _ h.2.1 h.2.2).elim
    apply Trace.step force
    exact trace_of_independent (U.erase u)
      (fun a ha b hb => hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      (fun a ha => hne a (mem_of_mem_erase ha))
  · have e := Finset.not_nonempty_iff_eq_empty.mp hn
    subst U
    exact .done
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hu

private theorem independent_of_cover [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {S : Finset V} (h : VertexCover H S) : Independent H (univ\S) := by
  intro u hu v hv hadj
  rcases h u v hadj with e|e
  · exact (mem_sdiff.mp hu).2 e
  · exact (mem_sdiff.mp hv).2 e

/-- On cographs without isolated vertices, the two invariants are equal.
The upper bound is constructive and uses no cograph assumption. -/
theorem cograph_psd_eq_cover [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hc : Cograph H) (hi : ∀u,∃v,H.Adj u v) :
    psdNumber H=coverNumber H := by
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ VertexCover H S}
  have hw : (univ : Finset V).card∈A := ⟨univ,rfl,fun u _ _ => Or.inl (mem_univ u)⟩
  obtain ⟨S,hS,hV⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=coverNumber H at hS
  have tr : Trace H (univ\S) := trace_of_independent _ (independent_of_cover hV) (fun u _ => hi u)
  have hu : psdNumber H≤S.card := Nat.sInf_le
    (s:={n | ∃ S : Finset V,S.card=n ∧ Trace H (univ\S)}) ⟨S,rfl,tr⟩
  exact le_antisymm (hS ▸ hu) (normalized_117 hc)

#print axioms cograph_psd_eq_cover
end CographPSD

namespace CographPSD
open Finset SimpleGraph
open scoped Classical

noncomputable def isolates [Fintype V] (H : SimpleGraph V) : Finset V :=
  univ.filter (fun v => ¬∃ w,H.Adj v w)

private theorem isolate_no_adj [Fintype V] {H : SimpleGraph V} {u : V}
    (hu : u∈isolates H) (v : V) : ¬ H.Adj u v :=
  fun h => (mem_filter.mp hu).2 ⟨v,h⟩

private theorem indep_with_isolates [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {J : Finset V} (hJ : Independent H J) :
    Independent H (J∪isolates H) := by
  intro u hu v hv hadj
  rcases mem_union.mp hu with hm|hm
  · rcases mem_union.mp hv with hn|hn
    · exact hJ u hm v hn hadj
    · exact isolate_no_adj hn u hadj.symm
  · exact isolate_no_adj hm v hadj

/-- Exact PSD forcing number of every finite cograph, accounting for isolated
vertices separately from the vertex-cover number. -/
theorem cograph_psd_eq_cover_plus_isolates [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hc : Cograph H) :
    psdNumber H=coverNumber H+(isolates H).card := by
  classical
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ VertexCover H S}
  have hw : (univ : Finset V).card∈A := ⟨univ,rfl,fun u _ _ => Or.inl (mem_univ u)⟩
  obtain ⟨S,hS,hV⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=coverNumber H at hS
  let T := S∪isolates H
  have hcov : VertexCover H T := by
    intro u v ha
    exact (hV u v ha).elim (fun h => Or.inl (mem_union_left _ h))
      (fun h => Or.inr (mem_union_left _ h))
  have hn : ∀u∈univ\T,∃w,H.Adj u w := by
    intro u hu
    by_contra he
    exact (mem_sdiff.mp hu).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  have tr : Trace H (univ\T) := trace_of_independent _ (independent_of_cover hcov) hn
  have upper : psdNumber H≤T.card := Nat.sInf_le
    (s:={n | ∃ S : Finset V,S.card=n ∧ Trace H (univ\S)}) ⟨T,rfl,tr⟩
  have up : psdNumber H≤coverNumber H+(isolates H).card :=
    upper.trans (hS ▸ card_union_le S (isolates H))
  apply le_antisymm up
  let P : Set ℕ := {n | ∃ R : Finset V,R.card=n ∧ Trace H (univ\R)}
  have w : (univ : Finset V).card∈P := ⟨univ,rfl,by rw [sdiff_self]; exact .done⟩
  obtain ⟨R,hR,hT⟩ := Nat.sInf_mem (s:=P) ⟨_,w⟩
  change R.card=psdNumber H at hR
  obtain ⟨J,hJ,he,hnJ⟩ := independent_from_psd hc hT ∅
    (by simp [Independent]) (by simp) (by simp [Anti]) (by simp [NoIsolatedIn])
  have hd : Disjoint J (isolates H) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v,hv'⟩ := hnJ u hu
    exact isolate_no_adj hv v hv'
  let Q := univ\(J∪isolates H)
  have hc' : VertexCover H Q := complement_independent_cover (indep_with_isolates hJ)
  have lhs : coverNumber H ≤ Q.card := Nat.sInf_le (s:=A) ⟨Q,rfl,hc'⟩
  have nT : (J∪isolates H).card≤Fintype.card V := card_le_univ _
  have nR : R.card≤Fintype.card V := card_le_univ _
  have hh : Q.card = Fintype.card V-((J∪isolates H).card) := by
    rw [show Q=univ\(J∪isolates H) from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
  rw [card_union_of_disjoint hd] at hh nT
  simp only [card_empty,zero_add,card_sdiff_of_subset (subset_univ _),card_univ] at he
  omega

#print axioms cograph_psd_eq_cover_plus_isolates
end CographPSD

namespace CographPSD
open Finset SimpleGraph
open scoped Classical

/-- Each white component meets the blue set through at most one blue vertex. -/
def OneBoundary (H : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ x∈U,∀ y∈U, (restr H U).Reachable x y →
    ∀ a b, a∉U → b∉U → H.Adj a x → H.Adj b y → a=b

private theorem restrict_mono {H : SimpleGraph V} {U T : Finset V} (h : U⊆T) :
    restr H U ≤ restr H T := fun _ _ adj => ⟨h adj.1,h adj.2.1,adj.2.2⟩

private theorem boundary_preserved [DecidableEq V] {H : SimpleGraph V}
    {U : Finset V} {p t : V} (prev : OneBoundary H U) (force : CanForce H U p t) :
    OneBoundary H (U.erase t) := by
  intro x hx y hy reach a b ha hb hax hby
  have hxU := mem_of_mem_erase hx
  have hyU := mem_of_mem_erase hy
  have reachU := reach.mono (restrict_mono (erase_subset t U))
  have no (x y : V) (hx : x∈U.erase t) (hy : y∈U.erase t)
      (hR : (restr H U).Reachable x y) (b : V) (hb : b∉U)
      (tx : H.Adj t x) (byy : H.Adj b y) : False := by
    have hreach : (restr H U).Reachable t y :=
      (show (restr H U).Adj t x from ⟨force.2.1,mem_of_mem_erase hx,tx⟩).reachable.trans hR
    have e : p=b := prev t force.2.1 y (mem_of_mem_erase hy) hreach p b force.1 hb force.2.2.1 byy
    have isT := force.2.2.2 y (mem_of_mem_erase hy) hreach (e.symm ▸ byy)
    exact (ne_of_mem_erase hy) isT
  by_cases ea : a=t
  · subst a
    by_cases eb : b=t
    · exact eb.symm
    · have hbn : b∉U := fun hm => hb (mem_erase.mpr ⟨eb,hm⟩)
      exact (no x y hx hy reachU b hbn hax hby).elim
  · have han : a∉U := fun hm => ha (mem_erase.mpr ⟨ea,hm⟩)
    by_cases eb : b=t
    · subst b
      exact (no y x hy hx reachU.symm a han hby hax).elim
    · have hbn : b∉U := fun hm => hb (mem_erase.mpr ⟨eb,hm⟩)
      exact prev x hxU y hyU reachU a b han hbn hax hby

/-- A nonempty white set whose components have at most one blue boundary
vertex cannot be cleared if all its vertices have two distinct neighbors. -/
private theorem not_trace_of_boundary [DecidableEq V] {H : SimpleGraph V}
    {U : Finset V} (hT : Trace H U) (hn : U.Nonempty) (hB : OneBoundary H U)
    (many : ∀u∈U,∃a b,a≠b ∧ H.Adj a u ∧ H.Adj b u) : False := by
  induction hT with
  | done => exact Finset.not_nonempty_empty hn
  | @step U p t h step ih =>
    by_cases ne : (U.erase t).Nonempty
    · exact ih ne (boundary_preserved hB h) (fun u hu => many u (mem_of_mem_erase hu))
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      have singleton : U={t} := by
        ext u
        simp only [mem_singleton]
        constructor
        · intro hu
          by_contra ht
          have hh : u∈U.erase t := mem_erase.mpr ⟨ht,hu⟩
          rw [empty] at hh
          exact notMem_empty _ hh
        · rintro rfl
          exact h.2.1
      obtain ⟨a,b,ab,ha,hb⟩ := many t h.2.1
      have haa : a∉U := by rw [singleton,mem_singleton]; exact ha.ne
      have hbb : b∉U := by rw [singleton,mem_singleton]; exact hb.ne
      exact ab (hB t h.2.1 t h.2.1 .rfl a b haa hbb ha hb)

private theorem component_trace [DecidableEq V] {H : SimpleGraph V} {U : Finset V}
    (hT : Trace H U) (C : H.ConnectedComponent) :
    Trace H (U.filter (fun v => v∈C)) := by
  classical
  induction hT with
  | done => simpa using Trace.done (H:=H)
  | @step U p t h step ih =>
    by_cases ht : t∈C
    · have hp : p∈C := C.mem_supp_of_adj_mem_supp ht h.2.2.1.symm
      have f : CanForce H (U.filter (fun v => v∈C)) p t := by
        refine ⟨fun hp' => h.1 (mem_filter.mp hp').1,mem_filter.mpr ⟨h.2.1,ht⟩,h.2.2.1,?_⟩
        intro w hw hr ha
        have hsub : U.filter (fun v => v∈C)⊆U := filter_subset _ _
        exact h.2.2.2 w (hsub hw) (hr.mono (restrict_mono hsub)) ha
      apply Trace.step f
      have e : (U.erase t).filter (fun v => v∈C)=(U.filter (fun v => v∈C)).erase t := by
        ext v
        simp only [mem_filter,mem_erase]
        tauto
      exact e ▸ ih
    · have e : (U.erase t).filter (fun v => v∈C)=U.filter (fun v => v∈C) := by
        ext v
        simp only [mem_filter,mem_erase]
        constructor
        · exact fun ⟨⟨_,h⟩,hh⟩ => ⟨h,hh⟩
        · rintro ⟨hu,hv⟩
          exact ⟨⟨fun e => ht (e ▸ hv),hu⟩,hv⟩
      exact e ▸ ih

private theorem at_least_one_seed [Fintype V] [DecidableEq V] {H : SimpleGraph V} {S : Finset V}
    (trace : Trace H (univ\S)) (C : H.ConnectedComponent) :
    1 ≤ (S.filter (fun v => v∈C)).card := by
  have t := component_trace trace C
  have hex : ∃ v, v∈C := C.nonempty_supp
  by_contra! h
  have none : ∀ u ∈ C,u∉S := by
    intro u hu hS
    have e : (S.filter (fun v => v∈C))=∅ := card_eq_zero.mp (by omega)
    have hm : u∈S.filter (fun v => v∈C) := mem_filter.mpr ⟨hS,hu⟩
    rw [e] at hm
    exact notMem_empty _ hm
  have hnonempty : ((univ\S).filter (fun v => v∈C)).Nonempty := by
    obtain ⟨v,hv⟩ := hex
    exact ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,none v hv⟩,hv⟩⟩
  generalize he : (univ\S).filter (fun v => v∈C)=U at t
  cases t with
  | done => exact Finset.not_nonempty_empty (he ▸ hnonempty)
  | step h _ =>
    have ht := mem_filter.mp (he.symm ▸ h.2.1)
    have hp := C.mem_supp_of_adj_mem_supp ht.2 h.2.2.1.symm
    exact h.1 (he ▸ mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,none _ hp⟩,hp⟩)

private theorem at_least_two_seeds [Fintype V] [DecidableEq V] {H : SimpleGraph V} {S : Finset V}
    (trace : Trace H (univ\S)) (C : H.ConnectedComponent)
    (many : ∀u∈C,∃a b,a≠b ∧ H.Adj a u ∧ H.Adj b u) :
    2 ≤ (S.filter (fun v => v∈C)).card := by
  let U := (univ\S).filter (fun v => v∈C)
  let A := S.filter (fun v => v∈C)
  by_contra! h
  change A.card<2 at h
  have one : ∀ a∈A,∀ b∈A,a=b := card_le_one.mp (by omega : A.card≤1)
  have t : Trace H U := component_trace trace C
  have boundary : OneBoundary H U := by
    intro x hx y hy _ a b ha hb hax hby
    have haC := C.mem_supp_of_adj_mem_supp (mem_filter.mp hx).2 hax.symm
    have hbC := C.mem_supp_of_adj_mem_supp (mem_filter.mp hy).2 hby.symm
    have aa : a∈A := by
      refine mem_filter.mpr ⟨?_,haC⟩
      by_contra hm
      exact ha (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hm⟩,haC⟩)
    have bb : b∈A := by
      refine mem_filter.mpr ⟨?_,hbC⟩
      by_contra hm
      exact hb (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hm⟩,hbC⟩)
    exact one a aa b bb
  have hn : U.Nonempty := by
    obtain ⟨u,hu⟩ := C.nonempty_supp
    obtain ⟨a,b,ab,ha,hb⟩ := many u hu
    have haC := C.mem_supp_of_adj_mem_supp hu ha.symm
    have hbC := C.mem_supp_of_adj_mem_supp hu hb.symm
    by_cases ha' : a∈S
    · have hb' : b∉S := fun hv => ab (one _ (mem_filter.mpr ⟨ha',haC⟩) _ (mem_filter.mpr ⟨hv,hbC⟩))
      exact ⟨b,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hb'⟩,hbC⟩⟩
    · exact ⟨a,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ha'⟩,haC⟩⟩
  exact not_trace_of_boundary t hn boundary (fun u hu => many u (mem_filter.mp hu).2)

#print axioms at_least_two_seeds
end CographPSD


namespace CographPSD
open Finset SimpleGraph
open scoped Classical
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A terminal blue set: no permitted k-force can add a new neighbor. -/
def Stable (k : ℕ) (X : Finset V) : Prop :=
  ∀ u ∈ X, ((G.neighborFinset u) \ X).card ≤ k → G.neighborFinset u ⊆ X

/-- Least-fixed-point definition: the closure of S is all of V iff every
terminal blue superset is all of V. -/
def Forces (k : ℕ) (S : Finset V) : Prop :=
  ∀ X : Finset V, S ⊆ X → Stable G k X → X = univ

private theorem spreads {k : ℕ} (hmax : ∀u, G.degree u ≤ k+1)
    {X : Finset V} (hx : Stable G k X) {u v : V} (huv : G.Reachable u v)
    (hu : u∈X ∧ G.neighborFinset u ⊆ X) : v ∈ X := by
  have step {a b : V} (h : G.Adj a b) (ha : a∈X ∧ G.neighborFinset a ⊆ X) :
      b∈X ∧ G.neighborFinset b ⊆ X := by
    have hb := ha.2 ((G.mem_neighborFinset a b).mpr h)
    refine ⟨hb,hx b hb ?_⟩
    have hsub : (G.neighborFinset b) \ X ⊆ (G.neighborFinset b).erase a := by
      intro z hz
      obtain ⟨hn,hw⟩ := mem_sdiff.mp hz
      exact mem_erase.mpr ⟨fun he => hw (he ▸ ha.1),hn⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset b a).mpr h.symm)] at hc
    change _ ≤ G.degree b - 1 at hc
    have := hmax b
    omega
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact hu.1
  | cons h p ih => exact ih (step h hu)

private theorem component_budget {k : ℕ} (hk : 0<k) (hmax : ∀u, G.degree u≤k+1)
    {S : Finset V} (hs : Trace G (univ\S)) (c : G.ConnectedComponent) :
    ∃ T : Finset V, T.card≤(S.filter (fun x => x∈c)).card ∧
      ∀ X : Finset V, T⊆X → Stable G k X → ∀ v∈c.supp, v∈X := by
  classical
  by_cases h : ∃u∈c.supp,G.degree u≤k
  · obtain ⟨u,huc,hu⟩ := h
    refine ⟨{u},?_,?_⟩
    · simpa only [card_singleton] using at_least_one_seed hs c
    · intro X hTX hX v hv
      have huX := hTX (mem_singleton_self u)
      have hd : ((G.neighborFinset u) \ X).card≤k :=
        (card_le_card sdiff_subset).trans hu
      exact spreads G hmax hX (c.reachable_of_mem_supp huc hv) ⟨huX,hX u huX hd⟩
  · have hmin (u : V) (hu : u∈c.supp) : 2≤G.degree u := by
      have hn : ¬G.degree u≤k := fun he => h ⟨u,hu,he⟩
      omega
    have many (u : V) (hu : u∈c.supp) : ∃ a b,a≠b ∧ G.Adj a u ∧ G.Adj b u := by
      have hh : 1<(G.neighborFinset u).card := by
        rw [card_neighborFinset_eq_degree]
        have := hmin u hu
        omega
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp hh
      exact ⟨a,b,ab,((G.mem_neighborFinset u a).mp ha).symm,((G.mem_neighborFinset u b).mp hb).symm⟩
    obtain ⟨s,hsc⟩ := c.nonempty_supp
    obtain ⟨a,b,ab,ha,hb⟩ := many s hsc
    refine ⟨{s,a},(card_insert_le ..).trans ?_,?_⟩
    · simpa using at_least_two_seeds hs c many
    · intro X hTX hX v hv
      have hsX : s∈X := hTX (by simp)
      have haX : a∈X := hTX (by simp)
      have hsub : (G.neighborFinset s)\X⊆(G.neighborFinset s).erase a := by
        intro z hz
        obtain ⟨hd,hb⟩ := mem_sdiff.mp hz
        exact mem_erase.mpr ⟨fun h => hb (h ▸ haX),hd⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem ((G.mem_neighborFinset s a).mpr ha.symm)] at hc
      change _ ≤ G.degree s-1 at hc
      have := hmax s
      exact spreads G hmax hX (c.reachable_of_mem_supp hsc hv) ⟨hsX,hX s hsX (by omega)⟩

/-- Each PSD forcing set supplies enough seeds for a k-forcing set in a
graph with maximum degree at most k+1. -/
theorem k_forcing_witness {k : ℕ} (hk : 0<k) (hmax : ∀u,G.degree u≤k+1)
    {S : Finset V} (hs : Trace G (univ\S)) :
    ∃ T : Finset V,T.card≤S.card ∧ Forces G k T := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  choose T hsize hcover using fun c => component_budget G hk hmax hs c
  refine ⟨univ.biUnion T,?_,?_⟩
  · calc
      _ ≤ ∑ c,(T c).card := card_biUnion_le
      _ ≤ ∑ c,(S.filter (fun x => x∈c)).card :=
        sum_le_sum (fun c _ => hsize c)
      _ = S.card := by
        change (∑ c,(S.filter (fun x => G.connectedComponentMk x=c)).card)=S.card
        simpa using
          (sum_card_fiberwise_eq_card_filter S (univ : Finset G.ConnectedComponent) G.connectedComponentMk)
  · intro X hTX hX
    apply eq_univ_of_forall
    intro v
    exact hcover (G.connectedComponentMk v) X
      (fun x hx=>hTX (mem_biUnion.mpr ⟨_,mem_univ _,hx⟩)) hX v rfl

noncomputable def forcingNumber (k : ℕ) : ℕ :=
  sInf {n | ∃ S : Finset V,S.card=n ∧ Forces G k S}

theorem forcing_le_psd {k : ℕ} (hk : 0<k) (hmax : ∀u,G.degree u≤k+1) :
    forcingNumber G k≤psdNumber G := by
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ Trace G (univ\S)}
  have w : (univ : Finset V).card∈A := ⟨univ,rfl,by rw [sdiff_self]; exact .done⟩
  obtain ⟨S,hS,Sf⟩ := Nat.sInf_mem (s:=A) ⟨_,w⟩
  change S.card=psdNumber G at hS
  obtain ⟨T,ht,hT⟩ := k_forcing_witness G hk hmax Sf
  have hh : forcingNumber G k≤T.card := Nat.sInf_le
    (s:={n | ∃ S : Finset V,S.card=n ∧ Forces G k S}) ⟨T,rfl,hT⟩
  exact hh.trans (hS ▸ ht)

/-- Normalized AutoGraphForge row 472, strictly strengthened by dropping the
cograph hypothesis. -/
theorem normalized_472 (hmax : ∀u,G.degree u≤3) :
    forcingNumber G 2≤psdNumber G := forcing_le_psd G (by decide) hmax

#print axioms forcing_le_psd
#print axioms normalized_472
end CographPSD
