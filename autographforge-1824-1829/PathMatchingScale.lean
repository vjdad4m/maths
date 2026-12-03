import PathTriameterMatching
import Mathlib.Tactic.Linarith

namespace PathTriameterMatching
open Finset SimpleGraph ClawFreeTree
open private walk_moves from PathRadius

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

private theorem lower {n : ℕ} (a b : Fin (n+3)) :
    b.val≤a.val+(pathGraph (n+3)).dist a b := by
  obtain ⟨p,len⟩ := (pathGraph_connected (n+2) a b).exists_walk_length_eq_dist
  have h := walk_moves p
  rwa [len] at h

theorem path_triameter_lower (n : ℕ) : 2*(n+2)≤TriangleFreeTriameter.triameter (pathGraph (n+3)) := by
  let P := pathGraph (n+3)
  let u : Fin (n+3) := ⟨0,by omega⟩
  let v : Fin (n+3) := ⟨1,by omega⟩
  let w : Fin (n+3) := ⟨n+2,by omega⟩
  have uv : u≠v := by intro e; have ee := congrArg Fin.val e; change 0=1 at ee; contradiction
  have uw : u≠w := by intro e; have ee := congrArg Fin.val e; change 0=n+2 at ee; omega
  have vw : v≠w := by intro e; have ee := congrArg Fin.val e; change 1=n+2 at ee; omega
  have le := TriangleFreeTriameter.le_triameter P uv uw vw
  have p := lower u v
  have q := lower v w
  have r := lower u w
  change 1≤0+P.dist u v at p
  change n+2≤1+P.dist v w at q
  change n+2≤0+P.dist u w at r
  change 2*(n+2)≤TriangleFreeTriameter.triameter P
  omega

theorem no_affine_slope_below_four (a b added : ℕ) (slope : a<4*b) :
    ∃ n,a*matchingNumber (pathGraph (n+3))+added <
      b*TriangleFreeTriameter.triameter (pathGraph (n+3)) := by
  let n := 2*added+4*b+2
  refine ⟨n,?_⟩
  have M := twice_matching_le_order (pathGraph (n+3))
  rw [Fintype.card_fin] at M
  have T := path_triameter_lower n
  have m := Nat.mul_le_mul_left a M
  have t := Nat.mul_le_mul_left (2*b) T
  have h := Nat.mul_le_mul_right (n+3) (show a+1≤4*b by omega)
  have e : n=2*added+4*b+2 := rfl
  nlinarith

#print axioms no_affine_slope_below_four
end PathTriameterMatching
