import CyclicOrdinal
import Mathlib.Topology.Path
import Mathlib.Topology.Algebra.Ring.Real

namespace LapComplement

abbrev Plane := ℝ×ℝ

def paraPoint (i : ℕ) : Plane := (i,(i:ℝ)^2)

def lineDet (a b c : Plane) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem lineDet_parabolic (a b c : ℕ) :
    lineDet (paraPoint a) (paraPoint b) (paraPoint c) =
      ((b:ℝ)-a)*((c:ℝ)-a)*((c:ℝ)-b) := by
  unfold paraPoint lineDet
  dsimp only
  ring

theorem para_det_zero_left (a b : ℕ) : lineDet (paraPoint a) (paraPoint b) (paraPoint a)=0 := by
  rw [lineDet_parabolic,sub_self,mul_zero,zero_mul]

theorem para_det_zero_right (a b : ℕ) : lineDet (paraPoint a) (paraPoint b) (paraPoint b)=0 := by
  rw [lineDet_parabolic,sub_self,mul_zero]

theorem lineDet_swap (a b c : Plane) : lineDet b a c= -lineDet a b c := by unfold lineDet; ring

theorem para_adjacent_strict (a c : ℕ) (ca : c≠a) (cb : c≠a+1) :
    0<lineDet (paraPoint a) (paraPoint (a+1)) (paraPoint c) := by
  rw [lineDet_parabolic,Nat.cast_succ,add_sub_cancel_left]
  simp only [one_mul]
  have side : c<a ∨ a+1<c := by omega
  rcases side with l|r
  · have l1 : (c:ℝ)<a := by exact_mod_cast l
    have l2 : (c:ℝ)<a+1 := by linarith only [l1]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr l1) (sub_neg.mpr l2)
  · have r1 : (a:ℝ)+1<c := by exact_mod_cast r
    have r2 : (a:ℝ)<c := by linarith only [r1]
    exact mul_pos (sub_pos.mpr r2) (sub_pos.mpr r1)

theorem para_endpoint_strict (a b c : ℕ) (lo : a<c) (hi : c<b) :
    lineDet (paraPoint a) (paraPoint b) (paraPoint c)<0 := by
  rw [lineDet_parabolic]
  have al : (a:ℝ)<c := by exact_mod_cast lo
  have ah : (c:ℝ)<b := by exact_mod_cast hi
  exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (al.trans ah)) (sub_pos.mpr al)) (sub_neg.mpr ah)

#print axioms para_endpoint_strict
end LapComplement
