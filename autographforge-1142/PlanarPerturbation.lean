import OrientationGeometry
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FunProp

/-! A finite diagram may be moved into general position without creating
intersections between originally disjoint edges. -/
namespace PlanarPerturbation
open Finset Set PlanarCertificates OrientationGeometry
set_option maxHeartbeats 6000000
abbrev Vertex (n : ℕ) := Fin n
variable {n : ℕ}
abbrev cap (n : ℕ) : ℝ := ((n:ℝ)+1)^2

def InGeneralPosition {V : Type*} (p : V→Point) : Prop :=
  ∀ a b c, a≠b → a≠c → b≠c → D (p a) (p b) (p c)≠0

def Independent {V : Type*} (G : SimpleGraph V) (p : V→Point) : Prop :=
  ∀ a b c d,G.Adj a b → G.Adj c d → a≠c → a≠d → b≠c → b≠d →
    ¬∃ x,Segment (p a) (p b) x ∧ Segment (p c) (p d) x


private def q (i : (Vertex n)) : Point := ((i.val : ℝ),(i.val:ℝ)^2)

private def move (p : (Vertex n)→Point) (ε : ℝ) (i : (Vertex n)) : Point :=
  ((p i).1+ε*(q i).1,(p i).2+ε*(q i).2)

private def metric (a b : Point) : ℝ := |a.1-b.1|+|a.2-b.2|

private theorem nonnegative (a b : Point) : 0≤metric a b :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem eq_of_metric_zero {a b : Point} (h : metric a b=0) : a=b := by
  have P := abs_nonneg (a.1-b.1)
  have Q := abs_nonneg (a.2-b.2)
  unfold metric at h
  have e : |a.1-b.1|=0 := by linarith
  have f : |a.2-b.2|=0 := by linarith
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp e)) (sub_eq_zero.mp (abs_eq_zero.mp f))

private theorem metric_symm (a b : Point) : metric a b=metric b a := by
  unfold metric
  rw [abs_sub_comm a.1 b.1,abs_sub_comm a.2 b.2]

private theorem metr_tri (a b c : Point) : metric a c≤metric a b+metric b c := by
  have h := abs_sub_le a.1 b.1 c.1
  have k := abs_sub_le a.2 b.2 c.2
  unfold metric
  linarith

private theorem cap_pos (n : ℕ) : 0<cap n := by positivity

private theorem q_bound (i : Vertex n) :
    0≤(q i).1 ∧ (q i).1≤cap n ∧ 0≤(q i).2 ∧ (q i).2≤cap n := by
  have H := i.isLt
  have capN : (i.val:ℝ)≤n := by exact_mod_cast H.le
  have low : 0≤(i.val:ℝ) := Nat.cast_nonneg _
  have lowN : 0≤(n:ℝ) := Nat.cast_nonneg _
  change 0≤(i.val:ℝ) ∧ (i.val:ℝ)≤cap n ∧ 0≤(i.val:ℝ)^2 ∧ (i.val:ℝ)^2≤cap n
  unfold cap
  refine ⟨low,?_,sq_nonneg _,?_⟩
  · nlinarith [sq_nonneg (n:ℝ)]
  · nlinarith [mul_nonneg (by linarith : 0≤(n:ℝ)+1-(i.val:ℝ))
      (by linarith : 0≤(n:ℝ)+1+(i.val:ℝ))]
 
private theorem move_small (p : (Vertex n)→Point) {ε : ℝ} (pos : 0≤ε) (a b : (Vertex n))
    {t : ℝ} (t0 : 0≤t) (t1 : t≤1) :
    metric (Mix (move p ε a) (move p ε b) t) (Mix (p a) (p b) t)≤2*cap n*ε := by
  have M (x y : ℝ) (xn : 0≤x) (yn : 0≤y) (xm : x≤cap n) (ym : y≤cap n) :
      |ε*((1-t)*x+t*y)|≤cap n*ε := by
    have e : 0≤1-t := by linarith
    have lo := add_nonneg (mul_nonneg e xn) (mul_nonneg t0 yn)
    have hi : (1-t)*x+t*y≤cap n := by
      have g := mul_le_mul_of_nonneg_left xm e
      have h := mul_le_mul_of_nonneg_left ym t0
      linarith
    rw [abs_of_nonneg (mul_nonneg pos lo),mul_comm (cap n)]
    exact mul_le_mul_of_nonneg_left hi pos
  have xx : (Mix (move p ε a) (move p ε b) t).1-(Mix (p a) (p b) t).1 =
      ε*((1-t)*(q a).1+t*(q b).1) := by simp [Mix,move]; ring
  have yy : (Mix (move p ε a) (move p ε b) t).2-(Mix (p a) (p b) t).2 =
      ε*((1-t)*(q a).2+t*(q b).2) := by simp [Mix,move]; ring
  unfold metric
  rw [xx,yy]
  have u := q_bound a
  have v := q_bound b
  have Q := M _ _ u.1 v.1 u.2.1 v.2.1
  have R := M _ _ u.2.2.1 v.2.2.1 u.2.2.2 v.2.2.2
  linarith

private theorem local_separation (p : (Vertex n)→Point) (a b c d : (Vertex n))
    (h : ¬∃ x,Segment (p a) (p b) x ∧ Segment (p c) (p d) x) :
    ∃ η : ℝ,0<η ∧ ∀ ε : ℝ,0<ε → ε<η →
      ¬∃ x,Segment (move p ε a) (move p ε b) x ∧ Segment (move p ε c) (move p ε d) x := by
  let R := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
  let f (z : ℝ×ℝ) := metric (Mix (p a) (p b) z.1) (Mix (p c) (p d) z.2)
  have cpt : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have ne : R.Nonempty := ⟨(0,0),by simp [R]⟩
  have cont : Continuous f := by unfold f metric Mix; fun_prop
  obtain ⟨z,hz,min⟩ := cpt.exists_isMinOn ne cont.continuousOn
  have hp : 0<f z := by
    apply lt_of_le_of_ne (nonnegative _ _)
    intro e
    have M := eq_of_metric_zero e.symm
    exact h ⟨Mix (p a) (p b) z.1,⟨z.1,hz.1.1,hz.1.2,rfl⟩,⟨z.2,hz.2.1,hz.2.2,M⟩⟩
  refine ⟨f z/(4*cap n+1),by positivity,?_⟩
  intro ε ε0 εlt bad
  obtain ⟨x,⟨s,s0,s1,aE⟩,t,t0,t1,bE⟩ := bad
  have hst : (s,t)∈R := ⟨⟨s0,s1⟩,⟨t0,t1⟩⟩
  have eq : Mix (move p ε a) (move p ε b) s=Mix (move p ε c) (move p ε d) t := aE.symm.trans bE
  have l := move_small p ε0.le a b s0 s1
  have r := move_small p ε0.le c d t0 t1
  have B : f (s,t)≤4*cap n*ε := by
    change metric (Mix (p a) (p b) s) (Mix (p c) (p d) t)≤_
    have J := metr_tri (Mix (p a) (p b) s) (Mix (move p ε a) (move p ε b) s) (Mix (p c) (p d) t)
    have L : metric (Mix (p a) (p b) s) (Mix (move p ε a) (move p ε b) s)≤2*cap n*ε := by
      rw [metric_symm]
      exact l
    have R : metric (Mix (move p ε a) (move p ε b) s) (Mix (p c) (p d) t)≤2*cap n*ε := eq.symm ▸ r
    linarith
  have L : f z≤f (s,t) := min hst
  have U : ε*(4*cap n+1)<f z :=
    (lt_div_iff₀ (by positivity : 0<4*cap n+1)).mp εlt
  nlinarith

private theorem uniform {I : Type*} [Fintype I] (P : I→ℝ→Prop)
    (h : ∀ i,∃ ε : ℝ,0<ε ∧ ∀ t,0<t → t<ε → P i t) :
    ∃ ε : ℝ,0<ε ∧ ∀ i t,0<t → t<ε → P i t := by
  classical
  have B (s : Finset I) : ∃ ε : ℝ,0<ε ∧ ∀ i∈s,∀ t,0<t → t<ε → P i t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i s hn ih =>
      obtain ⟨x,xp,hx⟩ := ih
      obtain ⟨y,yp,hy⟩ := h i
      refine ⟨min x y,lt_min xp yp,?_⟩
      intro a ha t tp tt
      rcases mem_insert.mp ha with rfl|hs
      · exact hy t tp (tt.trans_le (min_le_right _ _))
      · exact hx a hs t tp (tt.trans_le (min_le_left _ _))
  obtain ⟨x,hx,y⟩ := B univ
  exact ⟨x,hx,fun i t p q=>y i (mem_univ _) t p q⟩

private theorem preserve_all (G : SimpleGraph (Vertex n)) (p : Vertex n→Point)
    (h : Independent G p) :
    ∃ x : ℝ,0<x ∧ ∀ ε,0<ε → ε<x → Independent G (move p ε) := by
  let P (v : Vertex n×Vertex n×Vertex n×Vertex n) (t : ℝ) : Prop :=
    let a:=v.1; let b:=v.2.1; let c:=v.2.2.1; let d:=v.2.2.2
    G.Adj a b → G.Adj c d → a≠c → a≠d → b≠c → b≠d →
    ¬∃ x,Segment (move p t a) (move p t b) x ∧ Segment (move p t c) (move p t d) x
  have A (i : Vertex n×Vertex n×Vertex n×Vertex n) :
      ∃ x : ℝ,0<x ∧ ∀ t,0<t → t<x → P i t := by
    obtain ⟨a,b,c,d⟩ := i
    by_cases ok : G.Adj a b ∧ G.Adj c d ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d
    · obtain ⟨ab,cd,ac,ad,bc,bd⟩ := ok
      obtain ⟨x,xp,hx⟩ := local_separation p a b c d (h _ _ _ _ ab cd ac ad bc bd)
      exact ⟨x,xp,fun t tp tlt _ _ _ _ _ _=>hx t tp tlt⟩
    · exact ⟨1,by norm_num,fun _ _ _ e g ac ad bc bd=>False.elim (ok ⟨e,g,ac,ad,bc,bd⟩)⟩
  obtain ⟨x,hx,H⟩ := uniform P A
  exact ⟨x,hx,fun t tp tl a b c d=>H (a,b,c,d) t tp tl⟩

private theorem quad_finite {a : ℝ} (ha : a≠0) (b c : ℝ) :
    {x : ℝ | a*x^2+b*x+c=0}.Finite := by
  classical
  let R : Set ℝ := {x | a*x^2+b*x+c=0}
  change R.Finite
  by_cases hn : R.Nonempty
  · obtain ⟨x,hx⟩ := hn
    by_cases hm : ∃ y∈R,y≠x
    · obtain ⟨y,hy,yn⟩ := hm
      apply (Set.finite_insert.mpr (Set.finite_singleton y)).subset
      intro z hz
      by_cases ze : z=x
      · exact Set.mem_insert_iff.mpr (Or.inl ze)
      · have sum (u : ℝ) (hu : u∈R) (hn : u≠x) : a*(u+x)+b=0 := by
          have e : (u-x)*(a*(u+x)+b)=0 := by
            change a*u^2+b*u+c=0 at hu
            have hh : a*x^2+b*x+c=0 := hx
            calc
              _ = (a*u^2+b*u+c)-(a*x^2+b*x+c) := by ring
              _ = _ := by rw [hu,hh,sub_zero]
          exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hn)
        have u := sum z hz ze
        have v := sum y hy yn
        have W : a*(z-y)=0 := by linarith
        exact Set.mem_insert_iff.mpr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp W).resolve_left ha)))
    · apply (Set.finite_singleton x).subset
      intro y hy
      by_contra he
      exact hm ⟨y,hy,he⟩
  · have eq : R=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    exact eq ▸ Set.finite_empty

private theorem model_generic : InGeneralPosition (q (n:=n)) := by
  intro a b c ab ac bc
  change ((b.val:ℝ)-(a.val:ℝ))*((c.val:ℝ)^2-(a.val:ℝ)^2)-
    ((b.val:ℝ)^2-(a.val:ℝ)^2)*((c.val:ℝ)-(a.val:ℝ))≠0
  have P : (b.val:ℝ)≠(a.val:ℝ) := by intro e; exact ab (Fin.ext (by exact_mod_cast e.symm))
  have Q : (c.val:ℝ)≠(a.val:ℝ) := by intro e; exact ac (Fin.ext (by exact_mod_cast e.symm))
  have T : (c.val:ℝ)≠(b.val:ℝ) := by intro e; exact bc (Fin.ext (by exact_mod_cast e.symm))
  have F : ((b.val:ℝ)-(a.val:ℝ))*((c.val:ℝ)^2-(a.val:ℝ)^2)-
    ((b.val:ℝ)^2-(a.val:ℝ)^2)*((c.val:ℝ)-(a.val:ℝ)) =
    ((b.val:ℝ)-(a.val:ℝ))*((c.val:ℝ)-(a.val:ℝ))*((c.val:ℝ)-(b.val:ℝ)) := by ring
  rw [F]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr P) (sub_ne_zero.mpr Q)) (sub_ne_zero.mpr T)

private theorem bad_finite (p : (Vertex n)→Point) (a b c : (Vertex n)) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    {t : ℝ | D (move p t a) (move p t b) (move p t c)=0}.Finite := by
  let A := D (q a) (q b) (q c)
  let C := D (p a) (p b) (p c)
  let B := D (move p 1 a) (move p 1 b) (move p 1 c)-A-C
  have eq (t : ℝ) : D (move p t a) (move p t b) (move p t c)= A*t^2+B*t+C := by
    simp [A,B,C,move,D]
    ring
  have E : {t : ℝ | D (move p t a) (move p t b) (move p t c)=0} =
      {t : ℝ | A*t^2+B*t+C=0} := by ext t; simp [eq]
  rw [E]
  exact quad_finite (model_generic a b c ab ac bc) B C

theorem perturb_graph (G : SimpleGraph (Vertex n)) (p : Vertex n→Point)
    (h : Independent G p) :
    ∃ p' : Vertex n→Point,InGeneralPosition p' ∧ Independent G p' := by
  classical
  obtain ⟨x,xp,good⟩ := preserve_all G p h
  let B (r : (Vertex n)×(Vertex n)×(Vertex n)) : Set ℝ :=
    if r.1≠r.2.1 ∧ r.1≠r.2.2 ∧ r.2.1≠r.2.2 then
      {t : ℝ | D (move p t r.1) (move p t r.2.1) (move p t r.2.2)=0}
    else ∅
  have bf : (⋃ r,B r).Finite := by
    apply Set.finite_iUnion
    intro r
    by_cases h : r.1≠r.2.1 ∧ r.1≠r.2.2 ∧ r.2.1≠r.2.2
    · simpa only [B,if_pos h] using bad_finite p _ _ _ h.1 h.2.1 h.2.2
    · simp [B,h]
  obtain ⟨ε,ep,en⟩ := (Set.Ioo_infinite xp).exists_notMem_finite bf
  refine ⟨move p ε,?_,good ε ep.1 ep.2⟩
  intro a b c ab ac bc zero
  apply en
  apply Set.mem_iUnion.mpr
  refine ⟨(a,b,c),?_⟩
  simp [B,ab,ac,bc,zero]

#print axioms perturb_graph
end PlanarPerturbation
