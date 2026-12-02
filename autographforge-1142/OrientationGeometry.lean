import PlanarCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace OrientationGeometry
open PlanarCertificates

def D (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem swap (a b c : Point) : D b a c = -D a b c := by unfold D; ring

theorem rotate (a b c : Point) : D b c a = D a b c := by unfold D; ring

theorem swapLast (a b c : Point) : D a c b = -D a b c := by unfold D; ring

theorem plucker (a b c d e : Point) :
    D a b c * D a d e - D a b d * D a c e + D a b e * D a c d = 0 := by
  unfold D
  ring

theorem affine (a b c d : Point) :
    D a b c - D a b d + D a c d - D b c d = 0 := by
  unfold D
  ring

noncomputable abbrev positive (x : ℝ) : Bool := decide (0 < x)

theorem val_neg {x : ℝ} (h : x≤0) : positive x=false :=
  decide_eq_false (not_lt.mpr h)

theorem val_pos {x : ℝ} (h : 0<x) : positive x=true :=
  decide_eq_true h

theorem pos_neg {x : ℝ} (h : x≠0) : positive (-x)=!positive x := by
  rcases lt_or_gt_of_ne h with n|p
  · have H : 0 < -x := neg_pos.mpr n
    simp [positive,H,n.le]
  · have H : ¬0 < -x := not_lt_of_ge (neg_nonpos.mpr p.le)
    simp [positive,H,p]

theorem pos_product {x y : ℝ} (hx : x≠0) (hy : y≠0) :
    positive (x*y)=(positive x == positive y) := by
  rcases lt_or_gt_of_ne hx with nx|px <;> rcases lt_or_gt_of_ne hy with ny|py
  · rw [val_neg nx.le,val_neg ny.le,val_pos (mul_pos_of_neg_of_neg nx ny)]
    rfl
  · rw [val_neg nx.le,val_pos py,val_neg (mul_neg_of_neg_of_pos nx py).le]
    rfl
  · rw [val_pos px,val_neg ny.le,val_neg (mul_neg_of_pos_of_neg px ny).le]
    rfl
  · rw [val_pos px,val_pos py,val_pos (mul_pos px py)]
    rfl

theorem signs_not_all_same3 {a b c : ℝ} (na : a≠0) (nb : b≠0) (nc : c≠0)
    (sum : a+b+c=0) :
    ¬(positive a=positive b ∧ positive a=positive c) := by
  rintro ⟨e,f⟩
  rcases lt_or_gt_of_ne na with x|x
  · have y : ¬0<b := by
      have q : positive a=false := by simp [positive,x.le]
      exact of_decide_eq_false (e.symm.trans q)
    have z : ¬0<c := by
      have q : positive a=false := by simp [positive,x.le]
      exact of_decide_eq_false (f.symm.trans q)
    have B : b<0 := lt_of_le_of_ne (le_of_not_gt y) nb
    have C : c<0 := lt_of_le_of_ne (le_of_not_gt z) nc
    linarith
  · have q : positive a=true := by simp [positive,x]
    have y : 0<b := of_decide_eq_true (e.symm.trans q)
    have z : 0<c := of_decide_eq_true (f.symm.trans q)
    linarith

theorem signs_not_all_same4 {a b c d : ℝ} (na : a≠0) (nb : b≠0) (nc : c≠0) (nd : d≠0)
    (sum : a+b+c+d=0) :
    ¬(positive a=positive b ∧ positive a=positive c ∧ positive a=positive d) := by
  rintro ⟨e,f,g⟩
  rcases lt_or_gt_of_ne na with x|x
  · have q : positive a=false := by simp [positive,x.le]
    have y : b<0 := lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (e.symm.trans q))) nb
    have z : c<0 := lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (f.symm.trans q))) nc
    have t : d<0 := lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (g.symm.trans q))) nd
    linarith
  · have q : positive a=true := by simp [positive,x]
    have y : 0<b := of_decide_eq_true (e.symm.trans q)
    have z : 0<c := of_decide_eq_true (f.symm.trans q)
    have t : 0<d := of_decide_eq_true (g.symm.trans q)
    linarith

def Mix (a b : Point) (t : ℝ) : Point :=
  ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)

private theorem det_mix (a b c d : Point) (t : ℝ) :
    D a b (Mix c d t)=(1-t)*D a b c+t*D a b d := by
  simp [D,Mix]; ring

private theorem linear_root {a b : ℝ} (h : a*b<0) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ (1-t)*a+t*b=0 := by
  have P (u v : ℝ) (hu : 0<u) (hv : v<0) :
      ∃ t : ℝ,0<t ∧ t<1 ∧ (1-t)*u+t*v=0 := by
    have hd : 0<u-v := by linarith
    refine ⟨u/(u-v),div_pos hu hd,(div_lt_one hd).mpr (by linarith),?_⟩
    field_simp [ne_of_gt hd]
    ring
  rcases mul_neg_iff.mp h with ⟨ap,bn⟩|⟨an,bp⟩
  · exact P a b ap bn
  · obtain ⟨t,t0,t1,R⟩ := P b a bp an
    refine ⟨1-t,by linarith,by linarith,?_⟩
    calc
      _ = (1-t)*b+t*a := by ring
      _ = 0 := R

private theorem intersect_unique {a b c d p q : Point}
    (h : D a b d-D a b c≠0)
    (hp : D a b p=0) (hq : D a b q=0) (rp : D c d p=0) (rq : D c d q=0) :
    p=q := by
  apply Prod.ext
  · have e : (D a b d-D a b c)*(p.1-q.1)=0 := by
      calc
        _ = (D a b p-D a b q)*(d.1-c.1) - (D c d p-D c d q)*(b.1-a.1) := by
          unfold D; ring
        _ = _ := by simp [hp,hq,rp,rq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h)
  · have e : (D a b d-D a b c)*(p.2-q.2)=0 := by
      calc
        _ = (D a b p-D a b q)*(d.2-c.2) - (D c d p-D c d q)*(b.2-a.2) := by
          unfold D; ring
        _ = _ := by simp [hp,hq,rp,rq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h)

theorem opposite_sign_product {a b : ℝ} (na : a≠0) (nb : b≠0)
    (h : positive a≠positive b) : a*b<0 := by
  rcases lt_or_gt_of_ne na with x|x <;> rcases lt_or_gt_of_ne nb with y|y
  · exact False.elim (h ((val_neg x.le).trans (val_neg y.le).symm))
  · exact mul_neg_of_neg_of_pos x y
  · exact mul_neg_of_pos_of_neg x y
  · simp [positive,x,y] at h

theorem crossing {a b c d : Point} (h : D a b c*D a b d<0) (k : D c d a*D c d b<0) :
    ∃ p,Segment a b p ∧ Segment c d p := by
  obtain ⟨t,t0,t1,tz⟩ := linear_root k
  obtain ⟨s,s0,s1,sz⟩ := linear_root h
  let p := Mix a b t
  let q := Mix c d s
  have p0 : D a b p=0 := by simp [p,D,Mix]; ring
  have q0 : D c d q=0 := by simp [q,D,Mix]; ring
  have p1 : D c d p=0 := by exact (det_mix c d a b t).trans tz
  have q1 : D a b q=0 := by exact (det_mix a b c d s).trans sz
  have hD : D a b d-D a b c≠0 := by
    intro e
    have eq := sub_eq_zero.mp e
    rw [eq] at h
    exact (not_lt_of_ge (mul_self_nonneg _)) h
  have E := intersect_unique hD p0 q1 p1 q0
  use p
  refine ⟨⟨t,t0.le,t1.le,rfl⟩,?_⟩
  rw [E]
  exact ⟨s,s0.le,s1.le,rfl⟩

#print axioms plucker
#print axioms affine
#print axioms crossing
end OrientationGeometry
