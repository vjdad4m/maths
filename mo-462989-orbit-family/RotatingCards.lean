import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Rotational symmetry gives equal vertex-deleted cards without a
transposition of the two vertices. -/
namespace RotatingCards
open SimpleGraph

abbrev V := Fin 9
private def masks : V→ℕ := ![270,85,163,113,170,284,10,20,33]
private def bit (a b : V) : Bool := (masks a).testBit b.val
private theorem sym : ∀ a b,bit a b=bit b a := by decide
private theorem loop : ∀ a,bit a a=false := by decide

def G : SimpleGraph V where
  Adj a b := bit a b=true
  symm := ⟨fun _ _ h=>by rw [sym]; exact h⟩
  loopless := ⟨fun a h=>by rw [loop] at h; contradiction⟩

instance : DecidableRel G.Adj := fun a b=>inferInstanceAs (Decidable (bit a b=true))

private def rotate : V→V := ![1,2,0,4,5,3,7,8,6]
private theorem ri : Function.Injective rotate := by decide
private theorem preserve : ∀ a b,bit (rotate a) (rotate b)=bit a b := by decide

noncomputable def rotation : G ≃g G where
  toEquiv := Equiv.ofBijective rotate ⟨ri,Finite.injective_iff_surjective.mp ri⟩
  map_rel_iff' := by
    intro a b
    change (bit (rotate a) (rotate b)=true) ↔ (bit a b=true)
    rw [preserve]

private theorem rotated : rotation 0=1 := rfl

theorem deletion_iso :
    Nonempty (G.induce {x : V | x≠0} ≃g G.induce {x : V | x≠1}) := by
  let Q : V≃V := rotation.toEquiv
  have K (x : V) : x≠0 ↔ Q x≠1 := by
    refine ⟨fun xn x' =>xn (rotation.injective (x'.trans rotated.symm)),fun q h=>?_⟩
    exact q (h.symm ▸ rotated)
  refine ⟨⟨Q.subtypeEquiv K,?_⟩⟩
  intro a b
  change G.Adj (rotation a.val) (rotation b.val) ↔ G.Adj a.val b.val
  exact rotation.map_rel_iff

private theorem fixed_third : ∀ x : V,G.Adj 0 x → G.Adj 1 x → x=2 := by decide
private theorem fourth_neighbor :
    ∀ x : V,G.Adj 1 x → x≠0 → x≠2 → G.degree x=4 → x=4 := by decide
private theorem no_second_degree :
    ∀ x : V,G.Adj 4 x → G.Adj 0 x → G.degree x≠2 := by decide

private theorem degree_invariant (f : G ≃g G) (v : V) : G.degree (f v)=G.degree v := by
  rw [←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
  let E : G.neighborSet (f v) ≃ G.neighborSet v :=
    { toFun := fun x=>⟨f.symm x.val,by
        have h := f.symm.map_rel_iff.mpr x.prop
        rw [f.symm_apply_apply] at h
        exact h⟩
      invFun := fun x=>⟨f x.val,f.map_rel_iff.mpr x.prop⟩
      left_inv := fun x=>Subtype.ext (f.apply_symm_apply x.val)
      right_inv := fun x=>Subtype.ext (f.symm_apply_apply x.val) }
  exact Fintype.card_congr E

theorem no_swap : ¬∃ f : G ≃g G, f 0=1 ∧ f 1=0 := by
  rintro ⟨f,e0,e1⟩
  have A : G.Adj 1 (f 2) := e0 ▸ f.map_rel_iff.mpr (by decide : G.Adj 0 2)
  have B : G.Adj 0 (f 2) := e1 ▸ f.map_rel_iff.mpr (by decide : G.Adj 1 2)
  have e2 : f 2=2 := fixed_third _ B A
  have C : G.Adj 1 (f 3) := e0 ▸ f.map_rel_iff.mpr (by decide : G.Adj 0 3)
  have n0 : f 3≠0 := fun h=>(by decide : (3:V)≠1) (f.injective (h.trans e1.symm))
  have n2 : f 3≠2 := fun h=>(by decide : (3:V)≠2) (f.injective (h.trans e2.symm))
  have D : G.degree (f 3)=4 := (degree_invariant f 3).trans (by decide)
  have e3 : f 3=4 := fourth_neighbor _ C n0 n2 D
  have U : G.Adj 4 (f 6) := e3 ▸ f.map_rel_iff.mpr (by decide : G.Adj 3 6)
  have W : G.Adj 0 (f 6) := e1 ▸ f.map_rel_iff.mpr (by decide : G.Adj 1 6)
  exact no_second_degree _ U W ((degree_invariant f 6).trans (by decide))

#print axioms deletion_iso
#print axioms no_swap
end RotatingCards
