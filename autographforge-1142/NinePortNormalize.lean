import NineClassLogic
import PlanarTheorem

/-! Any nine-vertex graph with one vertex of degree two can put that vertex
at slot 8 and its two neighbors at slots 0 and 1. -/
namespace CubicAttachment.NinePort
open Finset SimpleGraph
set_option linter.unusedSimpArgs false

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

theorem perm_three {α : Type*} [DecidableEq α] (a b c u v w : α)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (uv : u≠v) (uw : u≠w) (vw : v≠w) :
    ∃ E : Equiv.Perm α,E a=u ∧ E b=v ∧ E c=w := by
  let f := Equiv.swap a u
  have fa : f a=u := Equiv.swap_apply_left a u
  let y := f.symm v
  have yb : f y=v := f.apply_symm_apply _
  have ay : a≠y := fun e=>uv (fa.symm.trans ((congrArg f e).trans yb))
  let p := Equiv.swap b y
  let g := p.trans f
  have ga : g a=u := by change f (p a)=u; rw [show p a=a from Equiv.swap_apply_of_ne_of_ne ab ay,fa]
  have gb : g b=v := by change f (p b)=v; rw [show p b=y from Equiv.swap_apply_left b y,yb]
  let z := g.symm w
  have zw : g z=w := g.apply_symm_apply _
  have az : a≠z := fun e=>uw (ga.symm.trans ((congrArg g e).trans zw))
  have bz : b≠z := fun e=>vw (gb.symm.trans ((congrArg g e).trans zw))
  let q := Equiv.swap c z
  exact ⟨q.trans g,
    by change g (q a)=u; rw [show q a=a from Equiv.swap_apply_of_ne_of_ne ac az,ga],
    by change g (q b)=v; rw [show q b=b from Equiv.swap_apply_of_ne_of_ne bc bz,gb],
    by change g (q c)=w; rw [show q c=z from Equiv.swap_apply_left c z,zw]⟩

theorem normalize (size : Fintype.card W=9) {port : W}
    (deg : ∀ a,H.degree a=if a=port then 2 else 3) :
    ∃ E : V ≃ W, E 8=port ∧ PortAnchored (H.comap E) ∧ DegreeAnchored (H.comap E) := by
  classical
  have dp : (H.neighborFinset port).card=2 := by rw [card_neighborFinset_eq_degree,deg,if_pos rfl]
  obtain ⟨a,b,ab,neighbor⟩ := card_eq_two.mp dp
  have eA : H.Adj port a := by
    apply (H.mem_neighborFinset port a).mp
    rw [neighbor]
    exact mem_insert_self _ _
  have eB : H.Adj port b := by
    apply (H.mem_neighborFinset port b).mp
    rw [neighbor]
    exact mem_insert_of_mem (mem_singleton_self _)
  let L : V ≃ W := Fintype.equivOfCardEq (by simpa using size.symm)
  obtain ⟨F,F8,F0,F1⟩ := perm_three (8:V) 0 1 (L.symm port) (L.symm a) (L.symm b)
    (by decide) (by decide) (by decide) (fun q=>eA.ne (L.symm.injective q))
    (fun q=>eB.ne (L.symm.injective q)) (fun q=>ab (L.symm.injective q))
  let E := F.trans L
  have p8 : E 8=port := by change L (F 8)=port; rw [F8,L.apply_symm_apply]
  have p0 : E 0=a := by change L (F 0)=a; rw [F0,L.apply_symm_apply]
  have p1 : E 1=b := by change L (F 1)=b; rw [F1,L.apply_symm_apply]
  refine ⟨E,p8,?_,?_⟩
  · intro j
    change H.Adj (E 8) (E j) ↔ _
    rw [p8,←H.mem_neighborFinset,neighbor,mem_insert,mem_singleton,←p0,←p1,E.injective.eq_iff,E.injective.eq_iff]
  · intro j
    have d : (H.comap E).degree j=H.degree (E j) := by
      rw [←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
      let e : (H.comap E).neighborSet j ≃ H.neighborSet (E j) := {
        toFun x := ⟨E x.val,x.prop⟩
        invFun y := ⟨E.symm y.val,by
          change H.Adj (E j) (E (E.symm y.val))
          rw [E.apply_symm_apply]
          exact y.prop⟩
        left_inv x := Subtype.ext (E.symm_apply_apply x.val)
        right_inv y := Subtype.ext (E.apply_symm_apply y.val) }
      exact Fintype.card_congr e
    rw [d,deg]
    have eq : E j=port ↔ j=8 := by rw [←p8]; exact E.injective.eq_iff
    simp [eq]

#print axioms normalize
end CubicAttachment.NinePort
