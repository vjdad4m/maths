import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Missing-edge lower bounds from identifiable private neighbors in a total
dominating set. -/
namespace TotalDominationPrivate
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

def Total (S : Finset V) : Prop := ∀ v, ∃ u ∈ S, G.Adj v u

def MinimalTotal (S : Finset V) : Prop :=
  Total G S ∧ ∀ T ⊂ S, ¬ Total G T

omit [Fintype V] in
theorem private_assignment {S : Finset V} (h : MinimalTotal G S) :
    ∃ p : S → V, ∀ x : S, ∀ y : S, G.Adj (p x) y ↔ x = y := by
  classical
  have one (x : S) : ∃ v, ∀ y : S, G.Adj v y ↔ x = y := by
    have ns := h.2 (S.erase x) (erase_ssubset x.2)
    unfold Total at ns
    push Not at ns
    obtain ⟨v,hv⟩ := ns
    obtain ⟨u,hu,ha⟩ := h.1 v
    have he : u = (x : V) := by
      by_contra hn
      exact hv u (mem_erase.mpr ⟨hn, hu⟩) ha
    refine ⟨v,fun y => ⟨?_,?_⟩⟩
    · intro hy
      by_contra hn
      have ne : (y : V) ≠ x := fun e => hn (Subtype.ext e.symm)
      exact hv y (mem_erase.mpr ⟨ne,y.2⟩) hy
    · rintro rfl
      simpa only [he] using ha
  choose p hp using one
  exact ⟨p,hp⟩

omit [Fintype V] [DecidableEq V] in
theorem private_injective {S : Finset V} {p : S → V}
    (hp : ∀ x y : S, G.Adj (p x) y ↔ x = y) : Function.Injective p := by
  intro x y he
  exact (hp x y).mp (he ▸ (hp y y).mpr rfl)

omit [Fintype V] [DecidableEq V] in
private theorem private_ne {S : Finset V} {p : S → V}
    (hp : ∀ x y : S, G.Adj (p x) y ↔ x = y) (x : S) : p x ≠ x :=
  G.ne_of_adj ((hp x x).mpr rfl)

/-- All ordered nonedges counted as darts of the complement. -/
private def dartOf {x y : V} (hne : x ≠ y) (h : ¬ G.Adj x y) : Gᶜ.Dart :=
  ⟨(x,y),⟨hne,h⟩⟩

private def outsideLabels {S : Finset V} (p : S → V) : Finset S :=
  univ.filter (fun x => p x ∉ S)

private def insideLabels {S : Finset V} (p : S → V) : Finset S :=
  univ.filter (fun x => p x ∈ S)

omit [Fintype V] in
private theorem label_card {S : Finset V} (p : S → V) :
    (outsideLabels p).card + (insideLabels p).card = S.card := by
  rw [Nat.add_comm]
  simpa [outsideLabels,insideLabels] using
    (Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (fun x => p x ∈ S))

omit [Fintype V] in
private theorem outside_card {S : Finset V} (p : S → V) :
    ((outsideLabels p).sigma (fun x => (univ : Finset S).erase x)).card
      = (outsideLabels p).card * (S.card-1) := by
  rw [Finset.card_sigma]
  simp

private def insideVertex {S : Finset V} (p : S → V)
    (x : {x // x ∈ insideLabels p}) : S :=
  ⟨p x.1, (Finset.mem_filter.mp x.2).2⟩

omit [Fintype V] in
private theorem inside_card {S : Finset V} {p : S → V}
    (hp : ∀ x y : S, G.Adj (p x) y ↔ x = y) :
    ((insideLabels p).attach.sigma (fun x => ((univ : Finset S).erase x.1).erase
      (insideVertex p x))).card = (insideLabels p).card * (S.card-2) := by
  rw [Finset.card_sigma]
  have h (x : {x // x ∈ insideLabels p}) :
      (((univ : Finset S).erase x.1).erase (insideVertex p x)).card = S.card-2 := by
    have ne : insideVertex p x ≠ x.1 := fun e => private_ne G hp x.1 (congrArg Subtype.val e)
    rw [card_erase_of_mem (by simp [ne]),card_erase_of_mem (mem_univ _)]
    simp
    omega
  simp_rw [h]
  simp

/-- Front and back external witnesses plus the internal witnesses are distinct
as directed complement edges. -/
theorem private_budget_refined {S : Finset V} {p : S → V}
    (hp : ∀ x y : S, G.Adj (p x) y ↔ x = y) [DecidableRel Gᶜ.Adj] :
    2*(outsideLabels p).card*(S.card-1) + (insideLabels p).card*(S.card-2) +
      (outsideLabels p).card*((insideLabels p).card-1) ≤ 2*Gᶜ.edgeFinset.card := by
  classical
  let E := (outsideLabels p).sigma (fun x => (univ : Finset S).erase x)
  let I := (insideLabels p).attach.sigma (fun x => ((univ : Finset S).erase x.1).erase
    (insideVertex p x))
  let ef (a : E) : Gᶜ.Dart :=
    let x := a.val.1
    let y := a.val.2
    have ho := (Finset.mem_filter.mp (Finset.mem_sigma.mp a.2).1).2
    have hy := (Finset.mem_sigma.mp a.2).2
    have ne : p x ≠ (y : V) := fun e => ho (e ▸ y.2)
    dartOf G ne (fun he => (Finset.ne_of_mem_erase hy) ((hp x y).mp he).symm)
  let inf (a : I) : Gᶜ.Dart :=
    let x := a.val.1
    let y := a.val.2
    have hy := (Finset.mem_sigma.mp a.2).2
    have ne : p x.1 ≠ (y : V) := fun e =>
      (Finset.ne_of_mem_erase hy) (Subtype.ext e.symm)
    dartOf G ne (fun he => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy))
      ((hp x.1 y).mp he).symm)
  have he (a : E) : (ef a).fst ∉ S ∧ (ef a).snd ∈ S := by
    rcases a with ⟨⟨x,y⟩,hx⟩
    exact ⟨(Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2,y.2⟩
  have hi (a : I) : (inf a).fst ∈ S ∧ (inf a).snd ∈ S := by
    rcases a with ⟨⟨x,y⟩,_⟩
    exact ⟨(Finset.mem_filter.mp x.2).2,y.2⟩
  have e_inj : Function.Injective ef := by
    rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨z,w⟩,hw⟩ h
    have e : x=z := private_injective G hp (congrArg (fun d : Gᶜ.Dart => d.fst) h)
    have f : y=w := Subtype.ext (congrArg (fun d : Gᶜ.Dart => d.snd) h)
    subst z; subst w; rfl
  have i_inj : Function.Injective inf := by
    rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨z,w⟩,hw⟩ h
    have e : x=z := Subtype.ext (private_injective G hp (congrArg (fun d : Gᶜ.Dart => d.fst) h))
    have f : y=w := Subtype.ext (congrArg (fun d : Gᶜ.Dart => d.snd) h)
    subst z; subst w; rfl
  let f : (E ⊕ E) ⊕ I → Gᶜ.Dart :=
    Sum.elim (Sum.elim ef (fun a => (ef a).symm)) inf
  have finj : Function.Injective f := by
    intro a b hab
    rcases a with (a|a)|a <;> rcases b with (b|b)|b
    · exact congrArg (fun x => Sum.inl (Sum.inl x)) (e_inj hab)
    · exact False.elim ((he a).1 (congrArg (fun d : Gᶜ.Dart => d.fst) hab ▸ (he b).2))
    · exact False.elim ((he a).1 (congrArg (fun d : Gᶜ.Dart => d.fst) hab ▸ (hi b).1))
    · exact False.elim ((he b).1 (congrArg (fun d : Gᶜ.Dart => d.fst) hab ▸ (he a).2))
    · have h' : ef a = ef b := by simpa [f] using congrArg Dart.symm hab
      exact congrArg (fun x => Sum.inl (Sum.inr x)) (e_inj h')
    · have eq : (ef a).fst = (inf b).snd := congrArg (fun d : Gᶜ.Dart => d.snd) hab
      exact False.elim ((he a).1 (eq ▸ (hi b).2))
    · exact False.elim ((he b).1 (congrArg (fun d : Gᶜ.Dart => d.fst) hab ▸ (hi a).1))
    · have eq : (inf a).snd = (ef b).fst := congrArg (fun d : Gᶜ.Dart => d.snd) hab
      exact False.elim ((he b).1 (eq ▸ (hi a).2))
    · exact congrArg Sum.inr (i_inj hab)
  let J := (insideLabels p).attach.image (insideVertex p)
  let K := (univ : Finset S) \ J
  let R := K.sigma (fun y => (insideLabels p).erase y)
  have hcJ : J.card = (insideLabels p).card := by
    dsimp [J]
    rw [card_image_of_injective]
    · simp
    · intro a b h
      exact Subtype.ext (private_injective G hp (congrArg Subtype.val h))
  have hcK : K.card = (outsideLabels p).card := by
    change ((univ : Finset S) \ J).card = (outsideLabels p).card
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe,hcJ]
    have := label_card p
    omega
  have minR : K.card * ((insideLabels p).card-1) ≤ R.card := by
    change K.card * ((insideLabels p).card-1) ≤ (K.sigma (fun y => (insideLabels p).erase y)).card
    rw [card_sigma]
    calc
      _ = ∑ _y ∈ K, ((insideLabels p).card-1) := by simp only [sum_const_nat]
      _ ≤ _ := sum_le_sum (fun _ _ => pred_card_le_card_erase)
  have np (a : R) : a.val.1 ∉ J :=
    (mem_sdiff.mp (mem_sigma.mp a.2).1).2
  have inner (a : R) : a.val.2 ∈ insideLabels p :=
    mem_of_mem_erase (mem_sigma.mp a.2).2
  let rf (a : R) : Gᶜ.Dart :=
    let y := a.val.1
    let x := a.val.2
    have ne : (y : V) ≠ p x := by
      intro h
      exact np a (mem_image.mpr ⟨⟨x,inner a⟩,mem_attach _ _,Subtype.ext h.symm⟩)
    dartOf G ne (fun h => (ne_of_mem_erase (mem_sigma.mp a.2).2) ((hp x y).mp h.symm))
  have rinj : Function.Injective rf := by
    rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨z,w⟩,hw⟩ h
    have e : x=z := Subtype.ext (congrArg (fun d : Gᶜ.Dart => d.fst) h)
    have f : y=w := private_injective G hp (congrArg (fun d : Gᶜ.Dart => d.snd) h)
    subst z; subst w; rfl
  have sep (a : (E ⊕ E) ⊕ I) (b : R) : f a ≠ rf b := by
    intro h
    rcases a with (a|a)|a
    · have e : (ef a).fst = (b.val.1 : V) := congrArg (fun d : Gᶜ.Dart => d.fst) h
      exact (he a).1 (e ▸ b.val.1.2)
    · have e : (ef a).fst = p b.val.2 := congrArg (fun d : Gᶜ.Dart => d.snd) h
      exact (he a).1 (e ▸ (mem_filter.mp (inner b)).2)
    · have e : p a.val.1.val = (b.val.1 : V) := congrArg (fun d : Gᶜ.Dart => d.fst) h
      exact np b (mem_image.mpr ⟨a.val.1,mem_attach _ _,Subtype.ext e⟩)
  let full : ((E ⊕ E) ⊕ I) ⊕ R → Gᶜ.Dart := Sum.elim f rf
  have fullinj : Function.Injective full := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (finj h)
      | inr b => exact (sep a b h).elim
    | inr a =>
      cases b with
      | inl b => exact (sep b a h.symm).elim
      | inr b => exact congrArg Sum.inr (rinj h)
  have hc := Fintype.card_le_of_injective full fullinj
  rw [Gᶜ.dart_card_eq_twice_card_edges] at hc
  simp only [Fintype.card_sum,Fintype.card_coe] at hc
  have ha : E.card = (outsideLabels p).card * (S.card-1) := outside_card p
  have hb : I.card = (insideLabels p).card * (S.card-2) := inside_card G hp
  rw [ha,hb] at hc
  rw [hcK] at minR
  apply le_trans (Nat.add_le_add_left minR _)
  simpa [two_mul,add_mul] using hc

theorem private_budget {S : Finset V} {p : S → V}
    (hp : ∀ x y : S, G.Adj (p x) y ↔ x = y) [DecidableRel Gᶜ.Adj] :
    2*(outsideLabels p).card*(S.card-1) + (insideLabels p).card*(S.card-2)
      ≤ 2*Gᶜ.edgeFinset.card :=
  (Nat.le_add_right _ _).trans (private_budget_refined G hp)

#print axioms private_budget
end TotalDominationPrivate

namespace TotalDominationPrivate
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem private_budget_natural {S : Finset V} {p : S → V} (hs : 2 ≤ S.card)
    (hp : ∀ x y : S, G.Adj (p x) y ↔ x = y) [DecidableRel Gᶜ.Adj] :
    S.card*(S.card-2) + (outsideLabels p).card*S.card ≤ 2*Gᶜ.edgeFinset.card := by
  have hc := label_card p
  have h := private_budget G hp
  have e : S.card*(S.card-2) + (outsideLabels p).card*S.card =
      2*(outsideLabels p).card*(S.card-1) + (insideLabels p).card*(S.card-2) := by
    have hh : S.card-2+S.card = 2*(S.card-1) := by omega
    calc
      _ = (outsideLabels p).card*(S.card-2+S.card) +
          (insideLabels p).card*(S.card-2) := by
            nth_rw 1 [← hc]
            ring
      _ = _ := by rw [hh]; ring
  rwa [e]

theorem missing_edges_of_minimal_total {S : Finset V} (hs : 2 ≤ S.card)
    (h : MinimalTotal G S) [DecidableRel Gᶜ.Adj] :
    S.card*(S.card-2) ≤ 2*Gᶜ.edgeFinset.card := by
  obtain ⟨p,hp⟩ := private_assignment G h
  exact (Nat.le_add_right _ _).trans (private_budget_natural G hs hp)

#print axioms missing_edges_of_minimal_total
end TotalDominationPrivate

namespace TotalDominationPrivate
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [Fintype V] in
/-- With at most one outside private witness, the induced graph on the total
dominating set is a perfect matching; in particular its order is even. -/
theorem even_of_at_most_one_outside {S : Finset V} {p : S → V} (ht : Total G S)
    (hp : ∀ x y : S, G.Adj (p x) y ↔ x = y)
    (hsmall : (outsideLabels p).card ≤ 1) : Even S.card := by
  classical
  let J := (insideLabels p).attach.image (insideVertex p)
  have hc : J.card = (insideLabels p).card := by
    dsimp [J]
    rw [card_image_of_injective]
    · simp
    · intro a b h
      exact Subtype.ext (private_injective G hp (congrArg Subtype.val h))
  have hs : ((univ : Finset S) \ J).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe,hc]
    have := label_card p
    omega
  have jprivate (u : S) (hu : u ∈ J) : ∃ x : S, p x = (u : V) := by
    obtain ⟨x,_,e⟩ := mem_image.mp hu
    exact ⟨x.1, congrArg Subtype.val e⟩
  let H := G.induce (↑S : Set V)
  rw [← Fintype.card_coe S]
  have uniq (u v w : S) (hv : G.Adj u v) (hw : G.Adj u w) : v=w := by
    by_cases hu : u ∈ J
    · obtain ⟨x,e⟩ := jprivate u hu
      exact ((hp x v).mp (e.symm ▸ hv)).symm.trans ((hp x w).mp (e.symm ▸ hw))
    · have hJ (z : S) (hz : z ≠ u) : z ∈ J := by
        by_contra hn
        have hsub : ({z,u} : Finset S) ⊆ (univ : Finset S) \ J := by
          intro y hy
          rcases mem_insert.mp hy with rfl | hh
          · simp [hn]
          · obtain rfl := mem_singleton.mp hh
            simp [hu]
        have hl : 2 ≤ ((univ : Finset S) \ J).card :=
          (show 2 ≤ ({z,u} : Finset S).card by simp [hz]).trans (card_le_card hsub)
        omega
      obtain ⟨x,ex⟩ := jprivate v (hJ v (fun e => G.ne_of_adj hv (congrArg Subtype.val e.symm)))
      obtain ⟨y,ey⟩ := jprivate w (hJ w (fun e => G.ne_of_adj hw (congrArg Subtype.val e.symm)))
      have hx : x = u := (hp x u).mp (ex.symm ▸ hv.symm)
      have hy : y = u := (hp y u).mp (ey.symm ▸ hw.symm)
      exact Subtype.ext (ex.symm.trans ((congrArg p (hx.trans hy.symm)).trans ey))
  have hd (u : S) : H.degree u = 1 := by
    obtain ⟨v,hv,ha⟩ := ht u
    let x : S := ⟨v,hv⟩
    have e : H.neighborFinset u = {x} := by
      ext w
      rw [mem_neighborFinset,mem_singleton]
      exact ⟨fun h => uniq u w x h ha,fun h => h.symm ▸ ha⟩
    rw [← card_neighborFinset_eq_degree,e,card_singleton]
  have he := H.sum_degrees_eq_twice_card_edges
  simp_rw [hd] at he
  exact ⟨H.edgeFinset.card, by simpa [two_mul] using he⟩

theorem missing_edges_of_odd_minimal_total {S : Finset V} (hs : 2 ≤ S.card)
    (h : MinimalTotal G S) (ho : Odd S.card) [DecidableRel Gᶜ.Adj] :
    S.card^2 ≤ 2*Gᶜ.edgeFinset.card := by
  obtain ⟨p,hp⟩ := private_assignment G h
  have he : 2 ≤ (outsideLabels p).card := by
    by_contra! hsmall
    obtain ⟨a,ha⟩ := ho
    obtain ⟨b,hb⟩ := even_of_at_most_one_outside G h.1 hp (by omega)
    omega
  have hb := private_budget_natural G hs hp
  have q := Nat.mul_le_mul_right S.card he
  have id : S.card^2 = S.card*(S.card-2) + 2*S.card := by
    rw [pow_two, mul_comm 2, ← mul_add, Nat.sub_add_cancel hs]
  rw [id]
  exact (Nat.add_le_add_left q _).trans hb

#print axioms missing_edges_of_odd_minimal_total
end TotalDominationPrivate

namespace TotalDominationPrivate
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [Fintype V] in
theorem at_least_two_of_total [Nonempty V] {S : Finset V} (h : Total G S) :
    2 ≤ S.card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨x,hx,_⟩ := h v
  obtain ⟨y,hy,hxy⟩ := h x
  have hh : ({x,y} : Finset V) ⊆ S := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hx
    · exact (mem_singleton.mp hu).symm ▸ hy
  have hc : ({x,y} : Finset V).card = 2 := by simp [hxy.ne]
  exact hc ▸ card_le_card hh

/-- At four or fewer missing edges no minimal total dominating set can have
size three or at least five; size four consumes the entire missing-edge budget. -/
theorem four_missing_frontier [Nonempty V] {S : Finset V} (h : MinimalTotal G S)
    [DecidableRel Gᶜ.Adj] (hq : Gᶜ.edgeFinset.card ≤ 4) :
    S.card = 2 ∨
      S.card = 4 ∧ Gᶜ.edgeFinset.card = 4 ∧
        ∃ p : S → V, (∀ x y : S, G.Adj (p x) y ↔ x = y) ∧ (∀ x, p x ∈ S) := by
  have hs := at_least_two_of_total G h.1
  have hbase := missing_edges_of_minimal_total G hs h
  have hbig : S.card ≤ 4 := by
    by_contra! hh
    have hm : 5*3 ≤ S.card*(S.card-2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hn3 : S.card ≠ 3 := by
    intro he
    have ho : Odd S.card := ⟨1,by omega⟩
    have hh := missing_edges_of_odd_minimal_total G hs h ho
    rw [he] at hh
    omega
  by_cases htwo : S.card=2
  · exact Or.inl htwo
  · have hfour : S.card=4 := by omega
    obtain ⟨p,hp⟩ := private_assignment G h
    have hbudget := private_budget_natural G hs hp
    rw [hfour] at hbudget
    have zero : (outsideLabels p).card = 0 := by omega
    exact Or.inr ⟨hfour,by omega,p,hp,fun x => by
      by_contra! hn
      have hh : x ∈ outsideLabels p := mem_filter.mpr ⟨mem_univ _,hn⟩
      rw [card_eq_zero.mp zero] at hh
      exact notMem_empty _ hh⟩

#print axioms four_missing_frontier
end TotalDominationPrivate

namespace TotalDominationPrivate
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The sharpened lower bound for odd k ≥ 3 is (k²+2k−5)/2 missing edges. -/
theorem missing_edges_odd_refined [Nonempty V] {T : Finset V} (h : MinimalTotal G T)
    (ho : Odd T.card) [DecidableRel Gᶜ.Adj] :
    T.card^2+2*T.card-5 ≤ 2*Gᶜ.edgeFinset.card := by
  obtain ⟨p,hp⟩ := private_assignment G h
  let k := T.card
  let s := (outsideLabels p).card
  let q := (insideLabels p).card
  let e := Gᶜ.edgeFinset.card
  have two : 2 ≤ k := at_least_two_of_total G h.1
  have hk : 3 ≤ k := by
    obtain ⟨a,ha⟩ := ho
    change k = _ at ha
    omega
  have hs : 2 ≤ s := by
    by_contra! hsmall
    have hh : (outsideLabels p).card ≤ 1 := by change s ≤ 1; omega
    obtain ⟨a,ha⟩ := ho
    obtain ⟨b,hb⟩ := even_of_at_most_one_outside G h.1 hp hh
    omega
  have hc : s+q=k := label_card p
  have hb : 2*s*(k-1)+q*(k-2)+s*(q-1) ≤ 2*e := private_budget_refined G hp
  have hc' : (s:ℤ)+(q:ℤ)=(k:ℤ) := by exact_mod_cast hc
  have hb' : (2:ℤ)*(s:ℤ)*((k:ℤ)-1)+(q:ℤ)*((k:ℤ)-2)+(s:ℤ)*((q:ℤ)-1) ≤ 2*(e:ℤ) := by
    have hh : (2:ℤ)*(s:ℤ)*((k-1:ℕ):ℤ)+(q:ℤ)*((k-2:ℕ):ℤ)+(s:ℤ)*((q-1:ℕ):ℤ)
        ≤ 2*(e:ℤ) := by exact_mod_cast hb
    rw [Int.ofNat_sub (by omega : 1 ≤ k), Int.ofNat_sub two] at hh
    have hm : (s:ℤ)*((q:ℤ)-1) ≤ (s:ℤ)*((q-1:ℕ):ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact (add_le_add le_rfl hm).trans (by simpa using hh)
  have eq : (2:ℤ)*(s:ℤ)*((k:ℤ)-1)+(q:ℤ)*((k:ℤ)-2)+(s:ℤ)*((q:ℤ)-1)
      = (k:ℤ)*((k:ℤ)-2)+(s:ℤ)*(2*(k:ℤ)-(s:ℤ)-1) := by
    rw [← hc']
    ring
  rw [eq] at hb'
  have zz : 0 ≤ ((s:ℤ)-2)*(2*(k:ℤ)-(s:ℤ)-3) :=
    mul_nonneg (by omega) (by omega)
  have bd : (k:ℤ)^2+2*(k:ℤ) ≤ 2*(e:ℤ)+6 := by nlinarith
  have bd' : k^2+2*k ≤ 2*e+6 := by exact_mod_cast bd
  obtain ⟨t,ht⟩ := ho.pow (n:=2)
  change k^2=2*t+1 at ht
  change k^2+2*k-5 ≤ 2*e
  omega

#print axioms private_budget_refined
#print axioms missing_edges_odd_refined
end TotalDominationPrivate

namespace TotalDominationPrivate
open Finset SimpleGraph

theorem minimalFromPrivate {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} (h : Total G S)
    (hp : ∀ x ∈ S, ∃ p, G.Adj p x ∧ ∀ y ∈ S, G.Adj p y → x=y) : MinimalTotal G S := by
  refine ⟨h,?_⟩
  intro T hT td
  obtain ⟨x,hx,ht⟩ := Finset.exists_of_ssubset hT
  obtain ⟨p,_,hw⟩ := hp x hx
  obtain ⟨y,hy,ha⟩ := td p
  have he := hw y (hT.subset hy) ha
  exact ht (he ▸ hy)

private abbrev OddV (m : ℕ) := (Fin m × Bool) ⊕ Fin 6

private def gadgetAdj (i j : Fin 6) : Prop :=
  i≠j ∧ (i=5 ∨ j=5 ∨
    (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
    (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
    (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) ∨
    (i=2 ∧ j=4) ∨ (i=4 ∧ j=2) ∨
    (i=3 ∧ j=4) ∨ (i=4 ∧ j=3))

private instance : DecidableRel gadgetAdj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem gadgetSymm : ∀ i j : Fin 6, gadgetAdj i j → gadgetAdj j i := by
  decide +kernel

private def oddG (m : ℕ) : SimpleGraph (OddV m) where
  Adj x y := match x,y with
    | .inl a,.inl b => a.1=b.1 ∧ a.2≠b.2
    | .inl _,.inr b => b=5
    | .inr a,.inl _ => a=5
    | .inr a,.inr b => gadgetAdj a b
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact h
    · exact h
    · exact gadgetSymm _ _ h⟩
  loopless := ⟨fun x => by
    cases x with
    | inl a => exact fun h => h.2 rfl
    | inr a => exact fun h => h.1 rfl⟩

private instance (m : ℕ) : DecidableRel (oddG m).Adj := fun x y => by
  cases x <;> cases y <;> unfold oddG <;> dsimp <;> infer_instance

private def oddMember {m : ℕ} (x : OddV m) : Prop :=
  match x with | .inl _ => True | .inr i => i.val < 3

private instance (m : ℕ) : DecidablePred (@oddMember m) := fun x => by
  cases x <;> unfold oddMember <;> infer_instance

private def oddSet (m : ℕ) : Finset (OddV m) :=
  univ.filter oddMember

private theorem odd_mem_left (m : ℕ) (u : Fin m × Bool) : Sum.inl u ∈ oddSet m := by
  simp [oddSet,oddMember]

private theorem odd_mem_right (m : ℕ) (i : Fin 6) : Sum.inr i ∈ oddSet m ↔ i.val < 3 := by
  simp [oddSet,oddMember]

private theorem odd_set_card (m : ℕ) : (oddSet m).card = 2*m+3 := by
  have hh : (oddSet m).card = ∑ x : OddV m, if oddMember x then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp [oddSet]
  rw [hh,Fintype.sum_sum_type]
  simp [oddMember,Nat.mul_comm]
  decide +kernel

private theorem odd_universal (m : ℕ) (x : OddV m) (h : x ≠ .inr 5) :
    (oddG m).Adj x (.inr 5) := by
  cases x with
  | inl a => rfl
  | inr i =>
    have e : i ≠ 5 := fun hi => h (congrArg Sum.inr hi)
    exact ⟨e, Or.inr (Or.inl rfl)⟩

private theorem odd_connected (m : ℕ) : (oddG m).Connected := by
  have p (a : OddV m) : (oddG m).Reachable a (.inr 5) := by
    by_cases h : a = .inr 5
    · subst a; exact .rfl
    · exact (odd_universal m a h).reachable
  exact ⟨fun a b => (p a).trans (p b).symm⟩

private theorem odd_minimal (m : ℕ) : MinimalTotal (oddG m) (oddSet m) := by
  apply minimalFromPrivate
  · intro v
    rcases v with ⟨i,b⟩|i
    · exact ⟨.inl (i,!b),odd_mem_left _ _,rfl,by cases b <;> simp⟩
    · fin_cases i
      all_goals
        first
        | exact ⟨.inr 0,(odd_mem_right _ _).mpr (by decide),by change gadgetAdj _ _; decide⟩
        | exact ⟨.inr 1,(odd_mem_right _ _).mpr (by decide),by change gadgetAdj _ _; decide⟩
        | exact ⟨.inr 2,(odd_mem_right _ _).mpr (by decide),by change gadgetAdj _ _; decide⟩
  · intro x hx
    rcases x with ⟨i,b⟩|i
    · refine ⟨.inl (i,!b),⟨rfl,by cases b <;> simp⟩,?_⟩
      intro y hy ha
      rcases y with ⟨j,c⟩|j
      · have ha' : i=j ∧ (!b)≠c := ha
        rcases ha' with ⟨rfl,ne⟩
        cases b <;> cases c <;> simp_all
      · have hj : j.val < 3 := (odd_mem_right _ _).mp hy
        have eq : j=5 := ha
        subst j; simp at hj
    · have hlt : i.val < 3 := (odd_mem_right _ _).mp hx
      let p : Fin 6 := if i=0 then 3 else if i=1 then 0 else 4
      have cert : ∀ (i : Fin 6), i.val < 3 →
          (let p : Fin 6 := if i=0 then 3 else if i=1 then 0 else 4
           p ≠ 5 ∧ gadgetAdj p i ∧ ∀ (j : Fin 6), j.val < 3 → gadgetAdj p j → i=j) := by
        decide +kernel
      obtain ⟨hn,ha,hU⟩ := cert i hlt
      refine ⟨.inr p,ha,?_⟩
      intro y hy hyA
      rcases y with a|j
      · exact (hn hyA).elim
      · exact congrArg Sum.inr (hU j ((odd_mem_right _ _).mp hy) hyA)

/-- Count complement degrees of the three-vertex path plus two private
witnesses, glued to a matching and one universal vertex. -/
private theorem odd_edge_card (m : ℕ) :
    2*(oddG m)ᶜ.edgeFinset.card = (2*m+3)^2+2*(2*m+3)-5 := by
  have rightPart (i : Fin 6) :
      (∑ j : Fin 6, if i ≠ j ∧ ¬gadgetAdj i j then (1:ℕ) else 0) = if i=5 then 0 else 2 := by
    revert i; decide +kernel
  have leftPart (i : Fin m) (b : Bool) :
      ∀ a : Fin m × Bool, (oddG m)ᶜ.Adj (.inl (i,b)) (.inl a) ↔ i≠a.1 := by
    rintro ⟨j,c⟩
    change (Sum.inl (i,b) ≠ (Sum.inl (j,c) : OddV m) ∧ ¬(i=j ∧ b≠c)) ↔ i≠j
    cases b <;> cases c <;> simp
  have dr (x : OddV m) : (oddG m)ᶜ.degree x = ∑ y, if (oddG m)ᶜ.Adj x y then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    rw [← sum_filter]
    simp only [sum_const_nat, Nat.mul_one]
  have dl (i : Fin m) (b : Bool) : (oddG m)ᶜ.degree (.inl (i,b)) = 2*(m-1)+5 := by
    rw [dr,Fintype.sum_sum_type]
    simp_rw [leftPart i b]
    have hR : (∑ j : Fin 6, if (oddG m)ᶜ.Adj (.inl (i,b)) (.inr j) then (1:ℕ) else 0) = 5 := by
      simp [SimpleGraph.compl_adj,oddG,Fin.sum_univ_succ]
    rw [hR,Fintype.sum_prod_type]
    have hinner (j : Fin m) : (∑ _b : Bool, if i ≠ j then (1:ℕ) else 0)
        = (if i ≠ j then 2 else 0) := by
      by_cases h : i ≠ j <;> simp [h]
    simp_rw [hinner]
    rw [← sum_filter]
    simp only [sum_const_nat]
    have hfilter : (univ.filter (fun a : Fin m => i ≠ a)).card = m-1 := by
      rw [show (univ.filter (fun a : Fin m => i ≠ a)) = univ.erase i by ext a; simp [ne_comm]]
      simp
    rw [hfilter]
    omega
  have dg (i : Fin 6) : (oddG m)ᶜ.degree (.inr i) = if i=5 then 0 else 2*m+2 := by
    rw [dr,Fintype.sum_sum_type]
    have hL : (∑ j : Fin m × Bool, if (oddG m)ᶜ.Adj (.inr i) (.inl j) then (1:ℕ) else 0) =
        if i=5 then 0 else 2*m := by
      change (∑ j : Fin m × Bool, if _ ∧ ¬i=5 then (1:ℕ) else 0) = _
      by_cases h : i=5 <;> simp [h,Fintype.card_prod,Nat.mul_comm]
    have hR : (∑ j : Fin 6, if (oddG m)ᶜ.Adj (.inr i) (.inr j) then (1:ℕ) else 0) =
        if i=5 then 0 else 2 := by
      simpa [SimpleGraph.compl_adj, oddG] using rightPart i
    rw [hL,hR]
    by_cases h : i=5 <;> simp [h]
  rw [← (oddG m)ᶜ.sum_degrees_eq_twice_card_edges,Fintype.sum_sum_type]
  have dl' (a : Fin m × Bool) : (oddG m)ᶜ.degree (.inl a) = 2*(m-1)+5 := dl a.1 a.2
  simp_rw [dl',dg]
  simp only [sum_const_nat,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  simp [Fin.sum_univ_succ]
  cases m with
  | zero => decide +kernel
  | succ m =>
    have z : Nat.succ m - 1 = m := rfl
    rw [z]
    have he : 5 ≤ (2 * m.succ + 3)^2 + 2 * (2 * m.succ + 3) := by
      have hx : 5 ≤ 2*m.succ+3 := by omega
      omega
    apply (Nat.eq_sub_of_add_eq ?_)
    ring

/-- At every odd cardinality ≥3, the refined bound is attained by a connected graph. -/
theorem odd_bound_sharp (m : ℕ) :
    ∃ (G : SimpleGraph (OddV m)) (S : Finset (OddV m)) (_ : DecidableRel Gᶜ.Adj),
      G.Connected ∧ MinimalTotal G S ∧ S.card=2*m+3 ∧
        2*Gᶜ.edgeFinset.card = S.card^2+2*S.card-5 := by
  refine ⟨oddG m,oddSet m,inferInstance,odd_connected m,odd_minimal m,odd_set_card m,?_⟩
  rw [odd_set_card]
  exact odd_edge_card m

#print axioms odd_bound_sharp
end TotalDominationPrivate

namespace TotalDominationPrivate
open Finset SimpleGraph

private abbrev EvenV (m : ℕ) := (Fin m × Bool) ⊕ Unit

private def evenG (m : ℕ) : SimpleGraph (EvenV m) where
  Adj u v := match u,v with
    | .inl a,.inl b => a.1=b.1 ∧ a.2≠b.2
    | .inr _,.inr _ => False
    | _,_ => True
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact trivial
    · exact trivial
    · exact h⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

private instance (m : ℕ) : DecidableRel (evenG m).Adj := fun u v => by
  cases u <;> cases v <;> unfold evenG <;> dsimp <;> infer_instance

private def evenS (m : ℕ) : Finset (EvenV m) :=
  Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩

private theorem even_set_card (m : ℕ) : (evenS m).card = 2*m := by
  simp [evenS,Nat.mul_comm]

private theorem left_in_even (m : ℕ) (u : Fin m × Bool) : Sum.inl u ∈ evenS m := by
  exact mem_map.mpr ⟨u,mem_univ _,rfl⟩

private theorem hub_not_in_even (m : ℕ) (u : Unit) : Sum.inr u ∉ evenS m := by
  intro h
  obtain ⟨a,_,he⟩ := mem_map.mp h
  have hbad : (Sum.inl a : EvenV m) = Sum.inr u := he
  cases hbad

private theorem even_connected (m : ℕ) : (evenG m).Connected := by
  have ha (u : EvenV m) : (evenG m).Reachable u (.inr ()) := by
    cases u with
    | inl a => exact (show (evenG m).Adj (.inl a) (.inr ()) from trivial).reachable
    | inr u => cases u; exact .rfl
  exact ⟨fun u v => (ha u).trans (ha v).symm⟩

private theorem even_minimal (m : ℕ) (hm : 0 < m) : MinimalTotal (evenG m) (evenS m) := by
  apply minimalFromPrivate
  · intro v
    rcases v with ⟨i,b⟩|u
    · exact ⟨.inl (i,!b),left_in_even _ _,rfl,by cases b <;> simp⟩
    · exact ⟨.inl (⟨0,hm⟩,false),left_in_even _ _, trivial⟩
  · intro x hx
    rcases x with ⟨i,b⟩|u
    · refine ⟨.inl (i,!b),⟨rfl,by cases b <;> simp⟩,?_⟩
      intro y hy ha
      rcases y with ⟨j,c⟩|u
      · have ha' : i=j ∧ (!b)≠c := ha
        rcases ha' with ⟨rfl,ne⟩
        cases b <;> cases c <;> simp_all
      · exact (hub_not_in_even m u hy).elim
    · exact (hub_not_in_even m u hx).elim

private theorem even_edge_card (m : ℕ) (hm : 0<m) :
    2*(evenG m)ᶜ.edgeFinset.card = (2*m)*(2*m-2) := by
  have leftPart (i : Fin m) (b : Bool) :
      ∀ a : Fin m × Bool, (evenG m)ᶜ.Adj (.inl (i,b)) (.inl a) ↔ i≠a.1 := by
    rintro ⟨j,c⟩
    change (Sum.inl (i,b) ≠ (Sum.inl (j,c) : EvenV m) ∧ ¬(i=j ∧ b≠c)) ↔ i≠j
    cases b <;> cases c <;> simp
  have dr (x : EvenV m) : (evenG m)ᶜ.degree x = ∑ y, if (evenG m)ᶜ.Adj x y then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← sum_filter]
    simp only [sum_const_nat,Nat.mul_one]
  have dl (i : Fin m) (b : Bool) : (evenG m)ᶜ.degree (.inl (i,b)) = 2*(m-1) := by
    rw [dr,Fintype.sum_sum_type]
    simp_rw [leftPart i b]
    have hR : (∑ j : Unit, if (evenG m)ᶜ.Adj (.inl (i,b)) (.inr j) then (1:ℕ) else 0) = 0 := by
      simp [SimpleGraph.compl_adj,evenG]
    rw [hR,add_zero,Fintype.sum_prod_type]
    have hinner (j : Fin m) : (∑ _b : Bool, if i ≠ j then (1:ℕ) else 0)
        = (if i ≠ j then 2 else 0) := by
      by_cases h : i ≠ j <;> simp [h]
    simp_rw [hinner]
    rw [← sum_filter]
    simp only [sum_const_nat]
    have hfilter : (univ.filter (fun a : Fin m => i ≠ a)).card = m-1 := by
      rw [show (univ.filter (fun a : Fin m => i ≠ a)) = univ.erase i by ext a; simp [ne_comm]]
      simp
    rw [hfilter,Nat.mul_comm]
  have dg (i : Unit) : (evenG m)ᶜ.degree (.inr i) = 0 := by
    cases i
    rw [dr,Fintype.sum_sum_type]
    simp [SimpleGraph.compl_adj,evenG]
  rw [← (evenG m)ᶜ.sum_degrees_eq_twice_card_edges,Fintype.sum_sum_type]
  have dl' (a : Fin m × Bool) : (evenG m)ᶜ.degree (.inl a) = 2*(m-1) := dl a.1 a.2
  simp_rw [dl',dg]
  simp [Fintype.card_prod,Nat.mul_comm]
  left
  omega

/-- At every even cardinality ≥2, the general lower bound is attained by a
connected graph: take a disjoint matching plus one universal vertex. -/
theorem even_bound_sharp (m : ℕ) (hm : 0 < m) :
    ∃ (G : SimpleGraph (EvenV m)) (S : Finset (EvenV m)) (_ : DecidableRel Gᶜ.Adj),
      G.Connected ∧ MinimalTotal G S ∧ S.card=2*m ∧
        2*Gᶜ.edgeFinset.card = S.card*(S.card-2) := by
  refine ⟨evenG m,evenS m,inferInstance,even_connected m,even_minimal m hm,even_set_card m,?_⟩
  rw [even_set_card]
  exact even_edge_card m hm

#print axioms even_bound_sharp
end TotalDominationPrivate

namespace TotalDominationPrivate
open Finset SimpleGraph

/-- Twice the exact minimum complement size for a minimal total dominating set
of cardinality k ≥ 2. Using twice the answer keeps the statement division-free. -/
def doubledMinimum (k : ℕ) : ℕ :=
  if k % 2 = 0 then k*(k-2) else k^2+2*k-5

theorem doubledMinimum_lower {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel Gᶜ.Adj] {S : Finset V} (h : MinimalTotal G S) :
    doubledMinimum S.card ≤ 2*Gᶜ.edgeFinset.card := by
  unfold doubledMinimum
  split
  · exact missing_edges_of_minimal_total G (at_least_two_of_total G h.1) h
  · rename_i ho
    have hodd : Odd S.card := ⟨S.card/2, by omega⟩
    exact missing_edges_odd_refined G h hodd

theorem doubledMinimum_attained (k : ℕ) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (S : Finset V) (_ : DecidableRel Gᶜ.Adj),
      G.Connected ∧ MinimalTotal G S ∧ S.card=k ∧
        2*Gᶜ.edgeFinset.card = doubledMinimum k := by
  by_cases he : k%2=0
  · have eq : k=2*(k/2) := by omega
    obtain ⟨G,S,dec,hc,hm,hs,hh⟩ := even_bound_sharp (k/2) (by omega)
    rw [← eq] at hs
    refine ⟨EvenV (k/2),inferInstance,inferInstance,G,S,dec,hc,hm,hs,?_⟩
    rw [hh,hs,doubledMinimum,if_pos he]
  · have eq : k=2*((k-3)/2)+3 := by omega
    obtain ⟨G,S,dec,hc,hm,hs,hh⟩ := odd_bound_sharp ((k-3)/2)
    rw [← eq] at hs
    refine ⟨OddV ((k-3)/2),inferInstance,inferInstance,G,S,dec,hc,hm,hs,?_⟩
    rw [hh,hs,doubledMinimum,if_neg he]

#print axioms doubledMinimum_lower
#print axioms doubledMinimum_attained
end TotalDominationPrivate
