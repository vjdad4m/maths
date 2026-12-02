import Mathlib.SetTheory.Cardinal.Finite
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

namespace CographPSD
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def componentCost (k : ℕ) (C : G.ConnectedComponent) : ℕ :=
  if ∃ u∈C,G.degree u≤k then 1 else 2

private theorem component_options {k : ℕ} (hmax : ∀u,G.degree u≤k+1)
    (C : G.ConnectedComponent) :
    ∃ T : Finset V,T.card≤componentCost G k C ∧
      ∀ X : Finset V,T⊆X → Stable G k X → ∀ v∈C,v∈X := by
  by_cases h : ∃u∈C,G.degree u≤k
  · obtain ⟨u,hu,low⟩ := h
    refine ⟨{u},by simp [componentCost,show ∃u∈C,G.degree u≤k from ⟨u,hu,low⟩],?_⟩
    intro X hTX hX v hv
    have huX := hTX (mem_singleton_self u)
    have hdeg : ((G.neighborFinset u)\X).card≤k := (card_le_card sdiff_subset).trans low
    exact spreads G hmax hX (C.reachable_of_mem_supp hu hv) ⟨huX,hX u huX hdeg⟩
  · obtain ⟨s,hs⟩ := C.nonempty_supp
    have deg : 0<G.degree s := by
      by_contra! h0
      exact h ⟨s,hs,by omega⟩
    obtain ⟨a,ha⟩ := (G.degree_pos_iff_exists_adj s).mp deg
    refine ⟨{s,a},(card_insert_le ..).trans (by simp [componentCost,h]),?_⟩
    intro X hTX hX v hv
    have hsX : s∈X := hTX (by simp)
    have haX : a∈X := hTX (by simp)
    have hsub : (G.neighborFinset s)\X⊆(G.neighborFinset s).erase a := by
      intro z hz
      obtain ⟨hd,hb⟩ := mem_sdiff.mp hz
      exact mem_erase.mpr ⟨fun h => hb (h ▸ haX),hd⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset s a).mpr ha)] at hc
    change _≤G.degree s-1 at hc
    have hi := hmax s
    exact spreads G hmax hX (C.reachable_of_mem_supp hs hv) ⟨hsX,hX s hsX (by omega)⟩

private theorem local_lower {k : ℕ} {S : Finset V} (hs : Forces G k S)
    (C : G.ConnectedComponent) : componentCost G k C≤(S.filter (fun x => x∈C)).card := by
  classical
  let A := S.filter (fun x => x∈C)
  let X := (univ : Finset V).filter (fun x => x∉C ∨ x∈S)
  have incl : S⊆X := fun x hx => mem_filter.mpr ⟨mem_univ _,Or.inr hx⟩
  have outside {u : V} (hu : u∉C) : G.neighborFinset u⊆X := by
    intro v hv
    have h := (G.mem_neighborFinset u v).mp hv
    exact mem_filter.mpr ⟨mem_univ _,Or.inl (fun hc => hu (C.mem_supp_of_adj_mem_supp hc h.symm))⟩
  by_cases hl : ∃u∈C,G.degree u≤k
  · rw [componentCost,if_pos hl]
    by_contra! hn
    change A.card<1 at hn
    have no : ∀u∈C,u∉S := by
      intro u hu hS
      have e : A=∅ := card_eq_zero.mp (by omega)
      have hm : u∈A := mem_filter.mpr ⟨hS,hu⟩
      rw [e] at hm
      exact notMem_empty _ hm
    have st : Stable G k X := by
      intro u hu hcard
      rcases (mem_filter.mp hu).2 with ho|hu'
      · exact outside ho
      · exact outside (fun hc => no u hc hu')
    have eq := hs X incl st
    obtain ⟨u,hu⟩ := C.nonempty_supp
    have h : u∈X := eq.symm ▸ mem_univ u
    exact ((mem_filter.mp h).2).elim (fun h => h hu) (no u hu)
  · rw [componentCost,if_neg hl]
    by_contra! hsmall
    change A.card<2 at hsmall
    have sole : ∀a∈A,∀b∈A,a=b := card_le_one.mp (by omega : A.card≤1)
    have not_mem (u v : V) (hu : u∈C) (hsu : u∈S) (ha : G.Adj u v) : v∉X := by
      intro hV
      have hv := C.mem_supp_of_adj_mem_supp hu ha
      rcases (mem_filter.mp hV).2 with h|h
      · exact h hv
      · exact ha.ne (sole u (mem_filter.mpr ⟨hsu,hu⟩) v (mem_filter.mpr ⟨h,hv⟩))
    have st : Stable G k X := by
      intro u hu hcard
      by_cases ho : u∈C
      · have hS : u∈S := ((mem_filter.mp hu).2).resolve_left (not_not.mpr ho)
        have eq : G.neighborFinset u\X=G.neighborFinset u := by
          ext v
          constructor
          · exact fun h => (mem_sdiff.mp h).1
          · intro h
            exact mem_sdiff.mpr ⟨h,not_mem u v ho hS ((G.mem_neighborFinset u v).mp h)⟩
        rw [eq,card_neighborFinset_eq_degree] at hcard
        exact (hl ⟨u,ho,hcard⟩).elim
      · exact outside ho
    have eq := hs X incl st
    obtain ⟨u,hu⟩ := C.nonempty_supp
    have h : u∈X := eq.symm ▸ mem_univ u
    have huS : u∈S := ((mem_filter.mp h).2).resolve_left (not_not.mpr hu)
    have deg : 0<G.degree u := by
      by_contra! hz
      exact hl ⟨u,hu,by omega⟩
    obtain ⟨v,hv⟩ := (G.degree_pos_iff_exists_adj u).mp deg
    exact not_mem u v hu huS hv (eq.symm ▸ mem_univ v)

/-- Exact component formula for graphs of maximum degree at most k+1:
one per component with a degree-at-most-k vertex, two per other component. -/
theorem forcing_eq_component_cost {k : ℕ} (hmax : ∀u,G.degree u≤k+1) :
    forcingNumber G k =
      letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
      ∑ C : G.ConnectedComponent,componentCost G k C := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  change forcingNumber G k=∑ C : G.ConnectedComponent,componentCost G k C
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ Forces G k S}
  have hw : (univ : Finset V).card∈A :=
    ⟨univ,rfl,fun T h _ => eq_univ_of_forall (fun v=>h (mem_univ v))⟩
  obtain ⟨S,hS,hF⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=forcingNumber G k at hS
  have low : (∑ C : G.ConnectedComponent,componentCost G k C)≤forcingNumber G k := by
    rw [← hS]
    calc
      _ ≤ ∑ C : G.ConnectedComponent,(S.filter (fun x => x∈C)).card :=
        sum_le_sum (fun C _=>local_lower G hF C)
      _ = S.card := by
        change (∑ C : G.ConnectedComponent,(S.filter (fun x=>G.connectedComponentMk x=C)).card)=S.card
        simpa using
          (sum_card_fiberwise_eq_card_filter S (univ : Finset G.ConnectedComponent) G.connectedComponentMk)
  choose T hsize hcover using fun C => component_options G hmax C
  let U := univ.biUnion T
  have hU : Forces G k U := by
    intro X hUX hX
    apply eq_univ_of_forall
    intro v
    exact hcover (G.connectedComponentMk v) X
      (fun z hz => hUX (mem_biUnion.mpr ⟨_,mem_univ _,hz⟩)) hX v rfl
  have hi : forcingNumber G k≤U.card := Nat.sInf_le (s:=A) ⟨U,rfl,hU⟩
  have hup : U.card≤∑ C : G.ConnectedComponent,componentCost G k C := by
    calc
      _ ≤ ∑ C,(T C).card := card_biUnion_le
      _ ≤ _ := sum_le_sum (fun C _=>hsize C)
  exact le_antisymm (hi.trans hup) low

#print axioms forcing_eq_component_cost
end CographPSD

namespace CographPSD
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem regular_k_forcing {k : ℕ} (h : ∀u,G.degree u=k+1) :
    forcingNumber G k=2*Nat.card G.ConnectedComponent := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [forcing_eq_component_cost G (fun u=>(h u).le)]
  simp [componentCost,h,Nat.card_eq_fintype_card,Nat.mul_comm]

theorem connected_regular_k_forcing {k : ℕ} (conn : G.Connected) (h : ∀u,G.degree u=k+1) :
    forcingNumber G k=2 := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨v⟩ := conn.nonempty
  have one (C : G.ConnectedComponent) : C=G.connectedComponentMk v := by
    obtain ⟨u,hu⟩ := C.exists_rep
    rw [← hu]
    exact ConnectedComponent.sound (conn.preconnected u v)
  let _ : Unique G.ConnectedComponent := ⟨⟨G.connectedComponentMk v⟩,one⟩
  rw [regular_k_forcing G h,Nat.card_eq_fintype_card,Fintype.card_unique]

def TotalForces (S : Finset V) : Prop :=
  Forces G 1 S ∧ ∀ u∈S,∃ v∈S,G.Adj u v

noncomputable def totalForcingNumber : ℕ :=
  sInf {n | ∃ S : Finset V,S.card=n ∧ TotalForces G S}

theorem total_forcing_defined :
    (∃ S : Finset V,TotalForces G S) ↔ (∀u,∃v,G.Adj u v) := by
  constructor
  · rintro ⟨S,hF,hTot⟩ u
    by_contra! h
    have hu : u∈S := by
      by_contra hs
      let X := (univ : Finset V).erase u
      have sub : S⊆X := fun v hv => mem_erase.mpr ⟨fun e => hs (e ▸ hv),mem_univ _⟩
      have st : Stable G 1 X := by
        intro v hv hcard z hz
        have hAdj := (G.mem_neighborFinset v z).mp hz
        exact mem_erase.mpr ⟨fun e => h v (e ▸ hAdj.symm),mem_univ _⟩
      have e := hF X sub st
      exact (notMem_erase u _) (e.symm ▸ mem_univ u)
    obtain ⟨v,hv,hadj⟩ := hTot u hu
    exact h v hadj
  · intro h
    refine ⟨univ,fun X sub _ => eq_univ_of_forall (fun v => sub (mem_univ v)),?_⟩
    intro u _
    obtain ⟨v,ha⟩ := h u
    exact ⟨v,mem_univ _,ha⟩

private theorem two_seeds_of_total {S : Finset V} (hs : TotalForces G S)
    (C : G.ConnectedComponent) : 2≤(S.filter (fun v=>v∈C)).card := by
  have h := local_lower G hs.1 C
  have cpos : 1≤componentCost G 1 C := by unfold componentCost; split <;> decide
  obtain ⟨u,hu⟩ := card_pos.mp (cpos.trans h)
  obtain ⟨hS,hC⟩ := mem_filter.mp hu
  obtain ⟨v,hv,ha⟩ := hs.2 u hS
  have hvC := C.mem_supp_of_adj_mem_supp hC ha
  have sub : ({u,v} : Finset V)⊆S.filter (fun v=>v∈C) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hu
    · obtain rfl := mem_singleton.mp hx
      exact mem_filter.mpr ⟨hv,hvC⟩
  have q := card_le_card sub
  simpa [ha.ne] using q

/-- On graphs of maximum degree two and with no isolated vertices, total
forcing uses exactly two seeds per connected component. -/
theorem total_forcing_degree_two (hi : ∀u,∃v,G.Adj u v) (hd : ∀u,G.degree u≤2) :
    totalForcingNumber G=2*Nat.card G.ConnectedComponent := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let m := Fintype.card G.ConnectedComponent
  have options (C : G.ConnectedComponent) : ∃ a b,a∈C ∧ b∈C ∧ G.Adj a b := by
    obtain ⟨a,ha⟩ := C.nonempty_supp
    obtain ⟨b,hb⟩ := hi a
    exact ⟨a,b,ha,C.mem_supp_of_adj_mem_supp ha hb,hb⟩
  choose a b ha hb hadj using options
  let T (C : G.ConnectedComponent) : Finset V := {a C,b C}
  let U := univ.biUnion T
  have seed (C : G.ConnectedComponent) : T C⊆U :=
    fun v hv=>mem_biUnion.mpr ⟨C,mem_univ _,hv⟩
  have hUF : TotalForces G U := by
    constructor
    · intro X hUX st
      apply eq_univ_of_forall
      intro v
      let C := G.connectedComponentMk v
      have hA : a C∈X := hUX (seed C (by simp [T]))
      have hB : b C∈X := hUX (seed C (by simp [T]))
      have hsub : (G.neighborFinset (a C))\X⊆(G.neighborFinset (a C)).erase (b C) := by
        intro t ht
        obtain ⟨hn,hh⟩ := mem_sdiff.mp ht
        exact mem_erase.mpr ⟨fun e=>hh (e ▸ hB),hn⟩
      have hD := card_le_card hsub
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (hadj C))] at hD
      change ((G.neighborFinset (a C))\X).card≤G.degree (a C)-1 at hD
      have hat := hd (a C)
      exact spreads G (k:=1) hd st (C.reachable_of_mem_supp (ha C) (by exact rfl))
        ⟨hA,st _ hA (by omega)⟩
    · intro v hv
      obtain ⟨C,_,hv⟩ := mem_biUnion.mp hv
      change v∈({a C,b C}:Finset V) at hv
      rcases mem_insert.mp hv with rfl|hh
      · exact ⟨b C,seed C (by simp [T]),hadj C⟩
      · obtain rfl := mem_singleton.mp hh
        exact ⟨a C,seed C (by simp [T]),(hadj C).symm⟩
  have card : U.card≤2*m := by
    calc
      _ ≤ ∑ C,(T C).card := card_biUnion_le
      _ ≤ ∑ _C : G.ConnectedComponent,(2:ℕ) := sum_le_sum (fun C _=>card_le_two)
      _ = _ := by simp [m,Nat.mul_comm]
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ TotalForces G S}
  have hw : U.card∈A := ⟨U,rfl,hUF⟩
  have upper : totalForcingNumber G≤2*m := (Nat.sInf_le hw).trans card
  obtain ⟨S,hS,hT⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=totalForcingNumber G at hS
  have lower : 2*m≤S.card := by
    calc
      _ = ∑ _C : G.ConnectedComponent,(2:ℕ) := by simp [m,Nat.mul_comm]
      _ ≤ ∑ C : G.ConnectedComponent,(S.filter (fun v=>v∈C)).card :=
        sum_le_sum (fun C _=>two_seeds_of_total G hT C)
      _ = _ := by
        change (∑ C : G.ConnectedComponent,(S.filter (fun v=>G.connectedComponentMk v=C)).card)=S.card
        simpa using
          (sum_card_fiberwise_eq_card_filter S (univ : Finset G.ConnectedComponent) G.connectedComponentMk)
  rw [Nat.card_eq_fintype_card]
  exact le_antisymm upper (hS ▸ lower)

def ClawFree : Prop :=
  ∀ v a b c,G.Adj v a → G.Adj v b → G.Adj v c →
    a≠b → a≠c → b≠c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

def TriangleFree : Prop :=
  ∀ v a b,G.Adj v a → G.Adj v b → ¬G.Adj a b

omit [DecidableEq V] in
private theorem degree_two_of_claw_and_triangle_free (hc : ClawFree G) (ht : TriangleFree G) :
    ∀ v,G.degree v≤2 := by
  intro v
  by_contra! h
  have hh : 2<(G.neighborFinset v).card := by rwa [card_neighborFinset_eq_degree]
  obtain ⟨a,ha,b,hb,c,hc',hab,hac,hbc⟩ := Finset.two_lt_card.mp hh
  have e := (G.mem_neighborFinset _ _).mp ha
  have f := (G.mem_neighborFinset _ _).mp hb
  have g := (G.mem_neighborFinset _ _).mp hc'
  rcases hc v a b c e f g hab hac hbc with h|h|h
  · exact ht v a b e f h
  · exact ht v a c e g h
  · exact ht v b c f g h

/-- The two inequalities in normalized rows 490 and 491 hold as an equality
on the entire defined domain. -/
theorem normalized_490_491 (hc : ClawFree G) (ht : TriangleFree G)
    (hi : ∀u,∃v,G.Adj u v) : totalForcingNumber G=2*forcingNumber G 2 := by
  have hd := degree_two_of_claw_and_triangle_free G hc ht
  have hT := total_forcing_degree_two G hi hd
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have f : forcingNumber G 2=Nat.card G.ConnectedComponent := by
    rw [forcing_eq_component_cost G (fun u=>(hd u).trans (by decide))]
    have hC (C : G.ConnectedComponent) : componentCost G 2 C=1 := by
      obtain ⟨v,hv⟩ := C.nonempty_supp
      rw [componentCost,if_pos ⟨v,hv,hd v⟩]
    simp [hC,Nat.card_eq_fintype_card]
  rw [hT,f]

#print axioms regular_k_forcing
#print axioms connected_regular_k_forcing
#print axioms normalized_490_491
end CographPSD
