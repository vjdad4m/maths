import SmallCappedSplit
import Mathlib.Tactic.FinCases

namespace SmallCapped
open SimpleGraph Finset
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000

private def apices : Finset V := {south,north}
private def apexLeft (S : Finset V) := apices \ S

private theorem apex_card : apices.card=2 := by decide +kernel

private theorem grid_ne_apex (r : R) (c : C) : grid r c∉apices := by
  have bounds : (grid r c).val<36 := by
    change 12*r.val+c.val<36
    have hi := r.isLt
    have ci := c.isLt
    omega
  intro h
  simp only [apices,mem_insert,mem_singleton] at h
  rcases h with e|e
  · rw [e] at bounds
    exact (by decide : ¬south.val<36) bounds
  · rw [e] at bounds
    exact (by decide : ¬north.val<36) bounds

private theorem deletion_count (S : Finset V) :
    (removedGrid S).card+(apices∩S).card≤S.card := by
  let D := (removedGrid S).image (fun p=>grid p.1 p.2)
  have d : D⊆S := by
    intro v h
    obtain ⟨p,e,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp e).2
  have sep : Disjoint D (apices∩S) := by
    refine disjoint_left.mpr ?_
    intro v h e
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact grid_ne_apex p.1 p.2 (mem_inter.mp e).1
  have union : D∪(apices∩S)⊆S := union_subset d (fun _ mem=>(mem_inter.mp mem).2)
  have count := card_le_card union
  rw [card_union_of_disjoint sep] at count
  unfold D at count
  rw [card_image_of_injective _ grid_inj] at count
  exact count

private def embedApex (S : Finset V) (v : apexLeft S) : retained S :=
  ⟨v.val,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp v.prop).2⟩⟩

private theorem apex_to_grid (S : Finset V) (v : apexLeft S) (c : C) (clean : Clear S c)
    (r : R) : (J S).Reachable (embedApex S v) (rv S r c (clean r)) := by
  have hp : v.val=south ∨ v.val=north := by
    simpa only [apices,mem_insert,mem_singleton] using (mem_sdiff.mp v.prop).1
  rcases hp with h|h
  · have e : (J S).Adj (embedApex S v) (rv S 0 c (clean 0)) := by
      change G.Adj v.val (grid 0 c)
      rw [h]
      exact bottom c
    exact e.reachable.trans (vertical S c clean 0 r)
  · have e : (J S).Adj (embedApex S v) (rv S 2 c (clean 2)) := by
      change G.Adj v.val (grid 2 c)
      rw [h]
      exact (top c).symm
    exact e.reachable.trans (vertical S c clean 2 r)

private theorem giant_apex (S : Finset V) (a : apexLeft S) (hgood : (Good S).Nonempty) :
    let u := embedApex S a
    3*(Good S).card+(apexLeft S).card≤Nat.card {v : retained S // (J S).Reachable u v} := by
  let A := Good S
  let B := apexLeft S
  let u := embedApex S a
  let Q := {v : retained S // (J S).Reachable u v}
  obtain ⟨c,hc⟩ := hgood
  let f : (R×A)⊕B → Q
    | .inl p=>⟨rv S p.1 p.2.val (good_clear S p.2.prop p.1),
        apex_to_grid S a p.2.val (good_clear S p.2.prop) p.1⟩
    | .inr b=>⟨embedApex S b,(apex_to_grid S a c (good_clear S hc) 0).trans
        (apex_to_grid S b c (good_clear S hc) 0).symm⟩
  have inj : Function.Injective f := by
    rintro (x|x) (y|y) eq
    · have e : grid x.1 x.2.val=grid y.1 y.2.val := congrArg (fun w : Q=>w.val.val) eq
      have same : (x.1,x.2.val)=(y.1,y.2.val) := grid_inj e
      exact congrArg Sum.inl (Prod.ext (congrArg (fun p : R×C=>p.1) same)
        (Subtype.ext (congrArg (fun p : R×C=>p.2) same)))
    · have e : grid x.1 x.2.val=y.val := congrArg (fun w : Q=>w.val.val) eq
      exact (grid_ne_apex x.1 x.2.val (e.symm ▸ (mem_sdiff.mp y.prop).1)).elim
    · have e : x.val=grid y.1 y.2.val := congrArg (fun w : Q=>w.val.val) eq
      exact (grid_ne_apex y.1 y.2.val (e ▸ (mem_sdiff.mp x.prop).1)).elim
    · have e : x.val=y.val := congrArg (fun w : Q=>w.val.val) eq
      exact congrArg Sum.inr (Subtype.ext e)
  have lb := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,Fintype.card_coe] at lb
  exact lb

theorem twelve_lower : 8≤splitting := by
  let K : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ WellSplit S}
  have ex : K.Nonempty := ⟨38,univ,by decide,by
    intro u
    exact ((mem_sdiff.mp u.prop).2 (mem_univ _)).elim⟩
  obtain ⟨S,size,ok⟩ := Nat.sInf_mem ex
  change S.card=splitting at size
  by_contra! h
  have ap := card_sdiff_add_card_inter apices S
  rw [apex_card] at ap
  change (apexLeft S).card+(apices∩S).card=2 at ap
  have del := deletion_count S
  have good := good_lower S
  have rem := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ,Fintype.card_fin] at rem
  change (retained S).card+S.card=38 at rem
  by_cases none : (apexLeft S).card=0
  · obtain ⟨u,hu⟩ := giant S (by omega)
    have k := ok u
    omega
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0<(apexLeft S).card by omega)
    have y := giant_apex S ⟨a,ha⟩ (card_pos.mp (by omega))
    have z := ok (embedApex S ⟨a,ha⟩)
    omega

private def remove : Finset V :=
  univ.filter (fun v=>v=south ∨ v=north ∨ v.val%12=0 ∨ v.val%12=6)
private def sector (v : V) : Bool := v.val%12<6

private theorem remove_size : remove.card=8 := by decide +kernel
private theorem sector_edge : ∀ a b : V,a∉remove → b∉remove →
    G.Adj a b → sector a=sector b := by
  intro a
  fin_cases a <;> decide +kernel
private theorem sector_size :
    ∀ b : Bool,((retained remove).filter fun v=>sector v=b).card≤15 := by decide +kernel
private theorem retained_size : (retained remove).card=30 := by decide +kernel

private theorem remove_splits : WellSplit remove := by
  intro u
  let S := retained remove
  let H := J remove
  have along {a b : S} (reach : H.Reachable a b) : sector a.val=sector b.val := by
    obtain ⟨w⟩ := reach
    induction w with
    | nil => rfl
    | cons e _ ih =>
      exact (sector_edge _ _ (mem_sdiff.mp (Subtype.prop _)).2
        (mem_sdiff.mp (Subtype.prop _)).2 e).trans ih
  let B := S.filter (fun x=>sector x=sector u.val)
  let f (v : {x : S // H.Reachable u x}) : B :=
    ⟨v.val.val,mem_filter.mpr ⟨v.val.prop,(along v.prop).symm⟩⟩
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (Subtype.ext (congrArg (fun v : B=>v.val) e))
  have cap := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α:=B),Fintype.card_coe] at cap
  have q : B.card≤15 := sector_size (sector u.val)
  rw [retained_size]
  exact cap.trans q

theorem splitting_exact : splitting=8 :=
  le_antisymm (Nat.sInf_le ⟨remove,remove_size,remove_splits⟩) twelve_lower

#print axioms splitting_exact
end SmallCapped
