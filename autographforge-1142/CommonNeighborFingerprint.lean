import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin

/-! A short relabeling-invariant fingerprint built from common neighbors. -/
namespace CubicAttachment.CommonNeighbor
open Finset SimpleGraph

variable {V : Type*} [Fintype V]

def count (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
  ∑ x, if G.Adj a x ∧ G.Adj b x then 1 else 0

def localScore (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : ℕ :=
  ∑ b, (count G a b)^2

def signature (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ×ℕ :=
  (∑ a,localScore G a,∑ a,if localScore G a=15 then 1 else 0)

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem count_iso (f : G ≃g H) (a b : V) : count H (f a) (f b)=count G a b := by
  unfold count
  calc
    _ = ∑ x, if H.Adj (f a) (f x) ∧ H.Adj (f b) (f x) then (1:ℕ) else 0 :=
      (f.toEquiv.sum_comp _).symm
    _ = _ := sum_congr rfl fun x _=>by simp only [f.map_rel_iff]

theorem localScore_iso (f : G ≃g H) (a : V) : localScore H (f a)=localScore G a := by
  unfold localScore
  calc
    _ = ∑ x, (count H (f a) (f x))^2 := (f.toEquiv.sum_comp _).symm
    _ = _ := sum_congr rfl fun x _=>by rw [count_iso f]

theorem signature_iso (f : G ≃g H) : signature G=signature H := by
  symm
  unfold signature
  congr 1
  · calc
      _ = ∑ x, localScore H (f x) := (f.toEquiv.sum_comp _).symm
      _ = _ := sum_congr rfl fun x _=>localScore_iso f x
  · calc
      _ = ∑ x, if localScore H (f x)=15 then (1:ℕ) else 0 := (f.toEquiv.sum_comp _).symm
      _ = _ := sum_congr rfl fun x _=>by rw [localScore_iso f]

#print axioms signature_iso
end CubicAttachment.CommonNeighbor
