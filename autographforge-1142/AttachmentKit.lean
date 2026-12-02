import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation

/-! A finite branch with one free degree, intended for attachment by a bridge. -/
namespace CubicAttachment
open Finset SimpleGraph

structure Kit where
  size : ℕ
  port : Fin size
  bit : Fin size → Fin size → Bool
  bsymm : ∀ a b,bit a b=true → bit b a=true
  bloop : ∀ a,bit a a=false
  btri : ∀ a b c,bit a b=true → bit a c=true → bit b c=false
  degreeOK : ∀ a, (univ.filter (fun b=>bit a b=true)).card=if a=port then 2 else 3
  parent : Fin size → Fin size
  level : Fin size → ℕ
  parentOK : ∀ a,a≠port → bit (parent a) a=true ∧ level (parent a)<level a

namespace Kit

def A (K : Kit) (u v : Fin K.size) : Prop := K.bit u v=true
instance (K : Kit) (u v : Fin K.size) : Decidable (K.A u v) :=
  inferInstanceAs (Decidable (K.bit u v=true))

theorem aSymm (K : Kit) {u v : Fin K.size} (h : K.A u v) : K.A v u := K.bsymm u v h

theorem aLoop (K : Kit) (u : Fin K.size) : ¬K.A u u := by
  intro h
  have p := K.bloop u
  change K.bit u u=true at h
  rw [h] at p
  contradiction

theorem aTri (K : Kit) (u v w : Fin K.size) (h : K.A u v) (j : K.A u w) : ¬K.A v w := by
  intro e
  have p := K.btri u v w h j
  change K.bit v w=true at e
  rw [e] at p
  contradiction

def G (K : Kit) : SimpleGraph (Fin K.size) where
  Adj := K.A
  symm := ⟨fun _ _ h=>K.aSymm h⟩
  loopless := ⟨K.aLoop⟩

instance (K : Kit) : DecidableRel K.G.Adj := fun a b=>inferInstanceAs (Decidable (K.A a b))

theorem deg (K : Kit) (u : Fin K.size) :
    K.G.degree u=(if u=K.port then 2 else 3) := by
  rw [←card_neighborFinset_eq_degree]
  have e : K.G.neighborFinset u=univ.filter (fun v=>K.bit u v=true) := by
    ext v
    simp only [K.G.mem_neighborFinset,mem_filter,mem_univ,true_and]
    rfl
  rw [e]
  exact K.degreeOK u

theorem parent_spec (K : Kit) (u : Fin K.size) (h : u≠K.port) :
    K.A (K.parent u) u ∧ K.level (K.parent u)<K.level u := K.parentOK u h

end Kit

end CubicAttachment
