import PendantPowerExact
import BurningUpper
import Mathlib.Tactic.Ring

namespace BurningForts
open Finset SimpleGraph
set_option linter.unusedSimpArgs false

theorem square_burn (r : ℕ) (pos : 0<r) : BurningUpper.BurnsIn (G (r*r)) (3*r+1) := by
  have P : 0<r*r := Nat.mul_pos pos pos
  let src (i : Fin (3*r+1)) : V (r*r) :=
    if h : i.val<r then (⟨i.val*r,Nat.mul_lt_mul_of_pos_right h pos⟩,0) else (⟨0,P⟩,0)
  refine ⟨src,?_⟩
  rintro ⟨u,a⟩
  have qlt : u.val/r<r := (Nat.div_lt_iff_lt_mul pos).mpr u.isLt
  let i : Fin (3*r+1) := ⟨u.val/r,by omega⟩
  let j : Fin (r*r) := ⟨(u.val/r)*r,Nat.mul_lt_mul_of_pos_right qlt pos⟩
  have sr : src i=(j,0) := by simp [src,i,j,qlt]
  have Q := Nat.div_add_mod u.val r
  have Z := Nat.mod_lt u.val pos
  have D := center_bound u j a
  change r*(u.val/r)+u.val%r=u.val at Q
  have Eq : r*(u.val/r)=j.val := Nat.mul_comm _ _
  rw [Eq] at Q
  have E : (G (r*r)).dist (u,a) (j,0)≤3*r+1-1-i.val := by
    have K : i.val<r := qlt
    omega
  refine ⟨i,?_⟩
  rw [sr,←((conn P) (u,a) (j,0)).coe_dist_eq_edist]
  exact_mod_cast E

theorem square_burning_bound (r : ℕ) (pos : 0<r) :
    BurningUpper.burning (G (r*r))≤3*r+1 := Nat.sInf_le (square_burn r pos)

theorem no_constant (p q : ℕ) (qpos : 0<q) :
    ∃ r : ℕ,0<r ∧ p*BurningUpper.burning (G (r*r))<q*power (r*r) := by
  let r := 4*p+1
  have rpos : 0<r := by omega
  have npos : 0<r*r := Nat.mul_pos rpos rpos
  refine ⟨r,rpos,?_⟩
  have L := Nat.mul_le_mul_left p (square_burning_bound r rpos)
  rw [exact_power npos]
  have U : r*r+1≤q*(r*r+1) := Nat.le_mul_of_pos_left _ qpos
  have E : p*(3*r+1)<r*r+1 := by
    have X : p*(3*r+1)=3*p*r+p := by ring
    have Y : r*r=4*p*r+r := by dsimp [r]; ring
    have B : 4*p*r=3*p*r+p*r := by ring
    rw [X,Y,B]
    have Z := Nat.le_mul_of_pos_right p rpos
    omega
  exact L.trans_lt (E.trans_le U)

#print axioms square_burn
#print axioms no_constant
end BurningForts
