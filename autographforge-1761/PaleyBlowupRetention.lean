import PaleyBlowup

namespace PaleySeventeen
open Finset SimpleGraph
set_option linter.style.haveILetI false
set_option maxHeartbeats 16000000

def BlowSplit {m : ℕ} (T : Finset (VT m)) : Prop :=
  ∀ x : T,Nat.card {y : T // ((blow m).induce (T : Set (VT m))).Reachable x y}≤(T.card+1)/2

private theorem outside_fiber_le_two {S : Finset V} {L : Type*} [DecidableEq L]
    (f : S→L) (same : ∀ a b : S,G.Adj a.val b.val → f a=f b)
    (p : L) (many : 3≤(fiber f p).card) :
    ((univ : Finset S) \ fiber f p).card≤2 := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
  have cap := triple_anti_cap a.val b.val c.val
    (fun e=>ab (Subtype.ext e)) (fun e=>ac (Subtype.ext e)) (fun e=>bc (Subtype.ext e))
  let X := (univ : Finset S) \ fiber f p
  have sub : X.image Subtype.val⊆tripleAnti a.val b.val c.val := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have yo : f y≠p := fun e=>(mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have cross (z : S) (zz : z∈fiber f p) : anti z.val y.val := by
      have pz : f z=p := (mem_filter.mp zz).2
      refine ⟨?_,?_⟩
      · intro eq
        exact yo ((congrArg f (Subtype.ext eq)).symm.trans pz)
      · intro e
        exact yo ((same z y e).symm.trans pz)
    exact mem_filter.mpr ⟨mem_univ _,cross a ha,cross b hb,cross c hc⟩
  have le := (card_le_card sub).trans cap
  rwa [card_image_of_injective _ Subtype.val_injective] at le

private def projOf {m : ℕ} {T : Finset (VT m)} (x : T) : proj T :=
  ⟨x.val.1,mem_image.mpr ⟨x.val,x.prop,rfl⟩⟩

theorem blow_small {m : ℕ} (hm : 0<m) (T : Finset (VT m)) (ok : BlowSplit T) :
    T.card≤5*m := by
  classical
  let B := proj T
  by_cases small : B.card≤5
  · exact (projection_count T).trans (Nat.mul_le_mul_right m small)
  let J := G.induce (B : Set V)
  let H := (blow m).induce (T : Set (VT m))
  let f : B→J.ConnectedComponent := J.connectedComponentMk
  have preserve (a b : B) (adj : G.Adj a.val b.val) : f a=f b :=
    ConnectedComponent.connectedComponentMk_eq_of_adj (G:=J) adj
  have largeFiber : ∃ a : B,3≤(fiber f (f a)).card := by
    by_contra! fail
    apply no_balanced_partition f (by omega) preserve
    intro a
    have hi := fail a
    omega
  obtain ⟨a,ea⟩ := largeFiber
  have out := outside_fiber_le_two f preserve (f a) ea
  obtain ⟨u,v,w,hu,hv,hw,uv,uw,vw⟩ := two_lt_card_iff.mp ea
  have a_same (x : B) (hx : x∈fiber f (f a)) : J.Reachable a x :=
    ConnectedComponent.exact ((mem_filter.mp hx).2.symm)
  have au := a_same u hu
  have av := a_same v hv
  have rep_exists (x : B) : ∃ y : T,y.val.1=x.val := by
    obtain ⟨y,hy,e⟩ := mem_image.mp x.prop
    exact ⟨⟨y,hy⟩,e⟩
  choose rep rep_eq using rep_exists
  let F : J →g H := ⟨rep,by
    intro x y edge
    change G.Adj (rep x).val.1 (rep y).val.1
    rw [rep_eq,rep_eq]
    exact edge⟩
  let Main := (univ : Finset T).filter (fun x=>f (projOf x)=f a)
  let Rest := (univ : Finset T) \ Main
  have joinR : Main.card+Rest.card=T.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ Main)
    rw [card_univ,Fintype.card_coe] at h
    simpa [Rest,Nat.add_comm] using h
  have mainBound : Main.card≤(T.card+1)/2 := by
    let into (x : Main) : {y : T // H.Reachable (rep a) y} := ⟨x.val,by
      let bx : B := projOf x.val
      have fx : f bx=f a := (mem_filter.mp x.prop).2
      have ax : J.Reachable a bx := ConnectedComponent.exact fx.symm
      have bn : (J.neighborSet bx).Nonempty := by
        by_cases ux : bx=u
        · rw [ux]
          exact Reachable.nonempty_neighborSet_left uv (au.symm.trans av)
        · exact Reachable.nonempty_neighborSet_left ux (ax.symm.trans au)
      obtain ⟨j,adj⟩ := bn
      have h1 : H.Adj (rep bx) (rep j) := F.map_rel adj
      have h2 : H.Adj (rep j) x.val := by
        change G.Adj (rep j).val.1 x.val.val.1
        rw [rep_eq]
        exact adj.symm
      exact (ax.map F).trans (h1.reachable.trans h2.reachable)⟩
    have injective : Function.Injective into := fun _ _ e=>Subtype.ext (congrArg (fun z : {y : T // H.Reachable (rep a) y}=>z.val) e)
    have l := Nat.card_le_card_of_injective into injective
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at l
    exact l.trans (ok (rep a))
  let imageRest := Rest.image Subtype.val
  have nn : imageRest.card=Rest.card := card_image_of_injective _ Subtype.val_injective
  let O := (univ : Finset B) \ fiber f (f a)
  have sub : proj imageRest⊆O.image Subtype.val := by
    intro x hx
    obtain ⟨w,wm,rfl⟩ := mem_image.mp hx
    obtain ⟨v,vr,rfl⟩ := mem_image.mp wm
    have far : f (projOf v)≠f a := fun e=>(mem_sdiff.mp vr).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact mem_image.mpr ⟨projOf v,mem_sdiff.mpr
      ⟨mem_univ _,fun m=>far (mem_filter.mp m).2⟩,rfl⟩
  have cap := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at cap
  have bar : (proj imageRest).card≤2 := cap.trans out
  have restCap := (projection_count imageRest).trans (Nat.mul_le_mul_right m bar)
  rw [nn] at restCap
  omega

#print axioms blow_small
end PaleySeventeen
