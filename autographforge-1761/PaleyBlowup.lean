import PaleyWellSplitting
import Mathlib.Data.Fintype.Prod

namespace PaleySeventeen
open Finset SimpleGraph
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

abbrev VT (m : ℕ) := V×Fin m

def blow (m : ℕ) : SimpleGraph (VT m) where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ a=>a.symm⟩
  loopless := ⟨fun _ a=>G.loopless.irrefl _ a⟩

instance (m : ℕ) : DecidableRel (blow m).Adj :=
  fun a b=>inferInstanceAs (Decidable (G.Adj a.1 b.1))

def proj {m : ℕ} (T : Finset (VT m)) : Finset V := T.image Prod.fst

theorem projection_count {m : ℕ} (T : Finset (VT m)) : T.card≤(proj T).card*m := by
  let f (x : T) : proj T×Fin m :=
    (⟨x.val.1,mem_image.mpr ⟨x.val,x.prop,rfl⟩⟩,x.val.2)
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : proj T×Fin m=>z.1.val) e) (congrArg (fun z : proj T×Fin m=>z.2) e)
  have h := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at h

theorem blow_connected (m : ℕ) (hm : 0<m) : (blow m).Connected := by
  let first : Fin m := ⟨0,hm⟩
  let F : G →g blow m := ⟨fun a=>(a,first),fun e=>e⟩
  letI : Nonempty (VT m) := ⟨(0,first)⟩
  have reach (a : VT m) : (blow m).Reachable a (F a.1) := by
    obtain ⟨b,e⟩ := connected.preconnected.exists_adj_of_nontrivial a.1
    have ab : (blow m).Adj a (F b) := e
    have ba : (blow m).Adj (F b) (F a.1) := e.symm
    exact ab.reachable.trans ba.reachable
  exact ⟨fun a b=>(reach a).trans (((connected a.1 b.1).map F).trans (reach b).symm)⟩

theorem blow_indep_exact (m : ℕ) : (blow m).indepNum=3*m := by
  apply le_antisymm
  · obtain ⟨T,ind⟩ := (blow m).exists_isNIndepSet_indepNum
    have base : G.IsIndepSet (proj T : Set V) := by
      intro a ha b hb nab edge
      obtain ⟨x,xt,xa⟩ := mem_image.mp ha
      obtain ⟨y,yt,yb⟩ := mem_image.mp hb
      have ne : x≠y := fun eq=>nab (xa.symm.trans ((congrArg Prod.fst eq).trans yb))
      exact ind.isIndepSet xt yt ne (show (blow m).Adj x y from by change G.Adj x.1 y.1; rw [xa,yb]; exact edge)
    have h := base.card_le_indepNum
    rw [independence_three] at h
    rw [←ind.card_eq]
    exact (projection_count T).trans (Nat.mul_le_mul_right m h)
  · let S : Finset V := {0,3,6}
    let H : Finset (VT m) := S ×ˢ (univ : Finset (Fin m))
    have no : ∀ a b : V,a∈S → b∈S → ¬G.Adj a b := by decide +kernel
    have ind : (blow m).IsIndepSet (H : Set (VT m)) := by
      intro x hx y hy _ edge
      exact no x.1 y.1 (mem_product.mp hx).1 (mem_product.mp hy).1 edge
    have l := ind.card_le_indepNum
    have s : S.card=3 := by decide +kernel
    rwa [card_product,s,card_univ,Fintype.card_fin] at l

theorem blow_clique_cap (m : ℕ) : (blow m).cliqueNum≤3 := by
  obtain ⟨T,h⟩ := (blow m).exists_isNClique_cliqueNum
  have inj : Set.InjOn Prod.fst (T : Set (VT m)) := by
    intro x hx y hy eq
    by_contra ne
    have ad := h.isClique hx hy ne
    change G.Adj x.1 y.1 at ad
    rw [eq] at ad
    exact G.loopless.irrefl _ ad
  have clique : G.IsClique (proj T : Set V) := by
    intro a ha b hb ne
    obtain ⟨x,xx,xa⟩ := mem_image.mp ha
    obtain ⟨y,yy,yb⟩ := mem_image.mp hb
    have different : x≠y := fun z=>ne (xa.symm.trans ((congrArg Prod.fst z).trans yb))
    have edge := h.isClique xx yy different
    change G.Adj x.1 y.1 at edge
    rwa [xa,yb] at edge
  have up := clique.card_le_cliqueNum
  have c : (proj T).card=T.card := card_image_of_injOn inj
  rw [c,h.card_eq] at up
  exact up.trans clique_le_three

#print axioms blow_connected
#print axioms blow_indep_exact
#print axioms blow_clique_cap
end PaleySeventeen
