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
