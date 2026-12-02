import PendantChain
import AttachmentDrawing
import ProperDrawing
import Mathlib.Tactic.Linarith

/-! Exact straight-line drawings for all lengths of the pendant chain. -/
namespace BurningForts
open Finset SimpleGraph PlanarCertificates PlaneDiagram
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000

private def block : SimpleGraph (Fin 6) where
  Adj := localAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private def coordinates : Fin 6→ℤ×ℤ :=
  ![(-1000,0),(1000,0),(0,-1000),(0,-3100),(-690,-4230),(700,-4170)]
private def endpoint : Fin 7→Fin 6×Fin 6 := ![(0,1),(0,2),(1,2),(2,3),(3,4),(3,5),(4,5)]

private theorem listed : ∀ a b : Fin 6,localAdj a b→∃ i : Fin 7,
    endpoint i=(a,b) ∨ endpoint i=(b,a) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

private theorem inside_drawing : IndependentDrawing block (pos coordinates) :=
  independent_from_lists block endpoint listed _
    (explicit_planar_drawing coordinates endpoint (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
private theorem inside_off : OffEdges block (pos coordinates) :=
  off_from_lists block endpoint listed _
    (explicit_planar_drawing coordinates endpoint (by decide) (by decide) (by decide) (by decide) (by decide)).2.1

def centerX {m : ℕ} (i : Fin m) : ℝ := 10*(i.val:ℝ)
noncomputable def points {m : ℕ} (v : V m) : Point :=
  aff (centerX v.1) 0 (1/1000) (1/1000) (pos coordinates v.2)

private theorem ports0 {m : ℕ} (i : Fin m) : points (i,0)=(centerX i-1,0) := by
  norm_num [points,aff,pos,coordinates,sub_eq_add_neg]
private theorem ports1 {m : ℕ} (i : Fin m) : points (i,1)=(centerX i+1,0) := by
  norm_num [points,aff,pos,coordinates]

private theorem point_bound {m : ℕ} (i : Fin m) (a : Fin 6) :
    centerX i-1≤(points (i,a)).1 ∧ (points (i,a)).1≤centerX i+1 := by
  fin_cases a <;> norm_num [points,aff,pos,coordinates] <;> linarith

private theorem inside_bound {m : ℕ} (i : Fin m) (a b : Fin 6) {p : Point}
    (h : Segment (points (i,a)) (points (i,b)) p) :
    centerX i-1≤p.1 ∧ p.1≤centerX i+1 :=
  segment_x_bounds h (point_bound i a).1 (point_bound i b).1
    (point_bound i a).2 (point_bound i b).2

private theorem orderX {m : ℕ} {a b : Fin m} (h : a.val≤b.val) : centerX a≤centerX b := by
  unfold centerX
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)
private theorem gapX {m : ℕ} {a b : Fin m} (h : a.val<b.val) : centerX a+2<centerX b := by
  have B : (a.val:ℝ)+1≤(b.val:ℝ) := by exact_mod_cast h
  unfold centerX
  linarith

private theorem bridge_bound {m : ℕ} {i j : Fin m} (s : i.val+1=j.val) {p : Point}
    (h : Segment (points (i,1)) (points (j,0)) p) :
    centerX i+1≤p.1 ∧ p.1≤centerX j-1 ∧ p.2=0 := by
  rw [ports1,ports0] at h
  have A := gapX (show i.val<j.val by omega)
  have Z : centerX i+1≤centerX j-1 := by linarith
  have bounds := segment_x_bounds h (by rfl) Z Z (by rfl)
  have yb : 0≤p.2 ∧ p.2≤0 := segment_y_bounds h (by exact le_refl _)
    (by exact le_refl _) (by exact le_refl _) (by exact le_refl _)
  exact ⟨bounds.1,bounds.2,le_antisymm yb.2 yb.1⟩

private def Common {V : Type*} (a b c d : V) : Prop := a=c ∨ a=d ∨ b=c ∨ b=d
private theorem flipEdges {V : Type*} {a b c d : V} (h : Common c d a b) : Common a b c d := by
  unfold Common at h ⊢
  grind
private theorem flipFirst {V : Type*} {a b c d : V} (h : Common b a c d) : Common a b c d := by
  unfold Common at h ⊢
  tauto
private theorem flipSecond {V : Type*} {a b c d : V} (h : Common a b d c) : Common a b c d := by
  unfold Common at h ⊢
  tauto

private theorem meet_inside {m : ℕ} (i j : Fin m) (a b c d : Fin 6)
    (ab : localAdj a b) (cd : localAdj c d) {p : Point}
    (h : Segment (points (i,a)) (points (i,b)) p)
    (g : Segment (points (j,c)) (points (j,d)) p) : Common (i,a) (i,b) (j,c) (j,d) := by
  classical
  by_cases e : i=j
  · subst j
    by_contra no
    have X : IndependentDrawing block (fun x=>points (i,x)) :=
      aff_independent inside_drawing (centerX i) 0 (r:=1/1000) (s:=1/1000) (by norm_num) (by norm_num)
    have ac : a≠c := fun E=>no (Or.inl (congrArg (Prod.mk i) E))
    have ad : a≠d := fun E=>no (Or.inr (Or.inl (congrArg (Prod.mk i) E)))
    have bc : b≠c := fun E=>no (Or.inr (Or.inr (Or.inl (congrArg (Prod.mk i) E))))
    have bd : b≠d := fun E=>no (Or.inr (Or.inr (Or.inr (congrArg (Prod.mk i) E))))
    exact X a b c d ab cd ac ad bc bd ⟨p,h,g⟩
  · exfalso
    have X := inside_bound i a b h
    have Y := inside_bound j c d g
    have z : i.val≠j.val := fun H=>e (Fin.ext H)
    rcases Nat.lt_or_gt_of_ne z with l|l
    · linarith [gapX l,X.2,Y.1]
    · linarith [gapX l,Y.2,X.1]

private theorem meet_inside_bridge {m : ℕ} (k i j : Fin m) (a b : Fin 6)
    (ab : localAdj a b) (s : i.val+1=j.val) {p : Point}
    (h : Segment (points (k,a)) (points (k,b)) p)
    (g : Segment (points (i,1)) (points (j,0)) p) : Common (k,a) (k,b) (i,1) (j,0) := by
  have X := inside_bound k a b h
  have Y := bridge_bound s g
  have M (w : Fin m) : OffEdges block (fun x=>points (w,x)) :=
    aff_off inside_off (centerX w) 0 (r:=1/1000) (s:=1/1000) (by norm_num) (by norm_num)
  by_cases A : k.val < i.val
  · exfalso
    linarith [gapX A,X.2,Y.1]
  by_cases B : j.val < k.val
  · exfalso
    linarith [gapX B,X.1,Y.2.1]
  have C : k=i ∨ k=j := by
    have t : k.val=i.val ∨ k.val=j.val := by omega
    exact t.elim (fun h=>Or.inl (Fin.ext h)) (fun h=>Or.inr (Fin.ext h))
  rcases C with C|C
  · subst k
    have eq : p=points (i,1) := by
      rw [ports1]
      exact Prod.ext (by linarith [X.2,Y.1]) Y.2.2
    by_cases A : a=1
    · exact Or.inl (congrArg (Prod.mk i) A)
    · by_cases B : b=1
      · exact Or.inr (Or.inr (Or.inl (congrArg (Prod.mk i) B)))
      · have pn : Segment (points (i,a)) (points (i,b)) (points (i,1)) := by rw [←eq]; exact h
        exact False.elim (M i a b 1 ab (fun e=>A e.symm) (fun e=>B e.symm) pn)
  · subst k
    have eq : p=points (j,0) := by
      rw [ports0]
      exact Prod.ext (by linarith [X.1,Y.2.1]) Y.2.2
    by_cases A : a=0
    · exact Or.inr (Or.inl (congrArg (Prod.mk j) A))
    · by_cases B : b=0
      · exact Or.inr (Or.inr (Or.inr (congrArg (Prod.mk j) B)))
      · have pn : Segment (points (j,a)) (points (j,b)) (points (j,0)) := by rw [←eq]; exact h
        exact False.elim (M j a b 0 ab (fun e=>A e.symm) (fun e=>B e.symm) pn)

private theorem meet_bridge {m : ℕ} (i j k l : Fin m)
    (s : i.val+1=j.val) (t : k.val+1=l.val) {p : Point}
    (h : Segment (points (i,1)) (points (j,0)) p)
    (g : Segment (points (k,1)) (points (l,0)) p) : Common (i,(1:Fin 6)) (j,0) (k,1) (l,0) := by
  have X := bridge_bound s h
  have Y := bridge_bound t g
  by_cases e : i=k
  · subst k
    exact Or.inl rfl
  · exfalso
    rcases Nat.lt_or_gt_of_ne (fun h=>e (Fin.ext h)) with l1|l1
    · have h : j.val ≤ k.val := by omega
      linarith [orderX h,X.2.1,Y.1]
    · have h : l.val ≤ i.val := by omega
      linarith [orderX h,Y.2.1,X.1]

private inductive Pattern (m : ℕ) : V m→V m→Prop
  | inner (i : Fin m) (a b : Fin 6) (e : localAdj a b) : Pattern m (i,a) (i,b)
  | link (i j : Fin m) (e : i.val+1=j.val) : Pattern m (i,1) (j,0)

private theorem pattern {m : ℕ} {a b : V m} (h : (G m).Adj a b) :
    Pattern m a b ∨ Pattern m b a := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  rcases h with ⟨e,z⟩|⟨d,e,f⟩|⟨d,e,f⟩
  · have E : i=j := e
    subst j
    exact Or.inl (.inner i a b z)
  · have E : a=1 := e
    have F : b=0 := f
    subst a; subst b
    exact Or.inl (.link i j d)
  · have E : a=0 := e
    have F : b=1 := f
    subst a; subst b
    exact Or.inr (.link j i d)

private theorem contact {m : ℕ} {a b c d : V m}
    (e : Pattern m a b) (f : Pattern m c d) {p : Point}
    (h : Segment (points a) (points b) p) (g : Segment (points c) (points d) p) :
    Common a b c d := by
  cases e <;> cases f
  · exact meet_inside _ _ _ _ _ _ ‹_› ‹_› h g
  · exact meet_inside_bridge _ _ _ _ _ ‹_› ‹_› h g
  · exact flipEdges (meet_inside_bridge _ _ _ _ _ ‹_› ‹_› g h)
  · exact meet_bridge _ _ _ _ ‹_› ‹_› h g

theorem independent_planar (m : ℕ) : CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing (G m) := by
  refine ⟨points,?_⟩
  intro a b c d ab cd ac ad bc bd bad
  obtain ⟨p,h,g⟩ := bad
  have K : Common a b c d := by
    rcases pattern ab with e|e <;> rcases pattern cd with f|f
    · exact contact e f h g
    · exact flipSecond (contact e f h ((segment_swap _ _ _).mp g))
    · exact flipFirst (contact e f ((segment_swap _ _ _).mp h) g)
    · exact flipFirst (flipSecond (contact e f ((segment_swap _ _ _).mp h) ((segment_swap _ _ _).mp g)))
  rcases K with e|e|e|e <;> contradiction

theorem geometric_planar {m : ℕ} (pos : 0<m) :
    CubicAttachment.ProperDrawing.HasGeometricDrawing (G m) := by
  apply CubicAttachment.ProperDrawing.improve (G m) _ (independent_planar m)
  simp [V]
  omega

#print axioms geometric_planar
end BurningForts
