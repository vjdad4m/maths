import SmallCappedRoutes
import Mathlib.SetTheory.Cardinal.Finite

namespace SmallCapped
open SimpleGraph Finset

def Good (S : Finset V) : Finset C := univ \ (removedGrid S).image Prod.snd

theorem good_lower (S : Finset V) : 12≤(Good S).card+(removedGrid S).card := by
  let B := (removedGrid S).image Prod.snd
  have le : B.card≤(removedGrid S).card := card_image_le
  have h := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ,Fintype.card_fin] at h
  change (Good S).card+B.card=12 at h
  omega

theorem good_clear (S : Finset V) {c : C} (g : c∈Good S) : Clear S c := by
  intro r h
  exact (mem_sdiff.mp g).2 (mem_image.mpr ⟨(r,c),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)

theorem giant (S : Finset V) (small : (removedGrid S).card≤5) :
    ∃ u : retained S, 21≤Nat.card {v : retained S // (J S).Reachable u v} := by
  let A := Good S
  have g := good_lower S
  have cap : 7≤A.card := by change 7≤(Good S).card; omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<A.card by omega)
  let u := rv S 0 c (good_clear S hc 0)
  let Q := {v : retained S // (J S).Reachable u v}
  let f (p : R×A) : Q :=
    ⟨rv S p.1 p.2.val (good_clear S p.2.prop p.1),
      (columns_conn S small c p.2.val (good_clear S hc) (good_clear S p.2.prop)).trans
        (vertical S p.2.val (good_clear S p.2.prop) 0 p.1)⟩
  have inj : Function.Injective f := by
    intro a b eq
    have e : grid a.1 a.2.val=grid b.1 b.2.val := congrArg (fun w : Q=>w.val.val) eq
    have same : (a.1,a.2.val)=(b.1,b.2.val) := grid_inj e
    exact Prod.ext (congrArg (fun p : R×C=>p.1) same) (Subtype.ext (congrArg (fun p : R×C=>p.2) same))
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at le
  refine ⟨u,?_⟩
  change 21≤Nat.card Q
  omega

def WellSplit (S : Finset V) : Prop :=
  ∀ u : retained S,Nat.card {v : retained S // (J S).Reachable u v}≤((retained S).card+1)/2

noncomputable def splitting : ℕ := sInf {n | ∃ S : Finset V,S.card=n ∧ WellSplit S}

theorem split_lower : 6≤splitting := by
  let K : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ WellSplit S}
  have ex : K.Nonempty := ⟨38,univ,by decide,by
    intro u
    have p := (mem_sdiff.mp u.prop).2
    exact (p (mem_univ _)).elim⟩
  obtain ⟨S,size,ok⟩ := Nat.sInf_mem ex
  change S.card=splitting at size
  by_contra! h
  have rg := removed_cap S
  obtain ⟨u,hu⟩ := giant S (by omega)
  have bad := ok u
  have cap : (retained S).card≤38 := by simpa using card_le_univ (retained S)
  omega

#print axioms split_lower
end SmallCapped
