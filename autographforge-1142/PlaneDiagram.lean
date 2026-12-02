import PlanarCertificates
import OrientationGeometry
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PlaneDiagram
set_option linter.unnecessarySeqFocus false
open Finset SimpleGraph PlanarCertificates OrientationGeometry
variable {V E : Type*}

def IndependentDrawing (G : SimpleGraph V) (p : V→Point) : Prop :=
  ∀ a b c d,G.Adj a b → G.Adj c d →
    a≠c → a≠d → b≠c → b≠d →
    ¬∃ x,Segment (p a) (p b) x ∧ Segment (p c) (p d) x

def OffEdges (G : SimpleGraph V) (p : V→Point) : Prop :=
  ∀ a b c,G.Adj a b → c≠a → c≠b → ¬Segment (p a) (p b) (p c)

section Lists
variable [DecidableEq V] (G : SimpleGraph V) (endpoint : E→V×V)
variable (edgeList : ∀ a b,G.Adj a b → ∃ i : E,endpoint i=(a,b) ∨ endpoint i=(b,a))

include edgeList in
theorem independent_from_lists (p : V→Point)
    (meets : ∀ i j x,i≠j →
      Segment (p (endpoint i).1) (p (endpoint i).2) x →
      Segment (p (endpoint j).1) (p (endpoint j).2) x →
      ∃ v∈ends endpoint i,v∈ends endpoint j ∧ x=p v) :
    IndependentDrawing G p := by
  intro a b c d ab cd ac ad bc bd bad
  obtain ⟨x,hab,hcd⟩ := bad
  obtain ⟨i,ei⟩ := edgeList a b ab
  obtain ⟨j,ej⟩ := edgeList c d cd
  have E : ends endpoint i={a,b} := by
    rcases ei with ei|ei <;> unfold ends <;> rw [ei] <;> simp [Finset.pair_comm]
  have F : ends endpoint j={c,d} := by
    rcases ej with ej|ej <;> unfold ends <;> rw [ej] <;> simp [Finset.pair_comm]
  have r : Disjoint ({a,b}:Finset _) {c,d} := by
    rw [Finset.disjoint_left]
    intro x h g
    simp only [mem_insert,mem_singleton] at h g
    rcases h with rfl|rfl <;> rcases g with h|h
    · exact ac h
    · exact ad h
    · exact bc h
    · exact bd h
  have ne : i≠j := by
    intro h; subst j
    rw [←E,←F] at r
    have H := Finset.disjoint_left.mp r
    exact H (mem_insert_self _ _) (mem_insert_self _ _)
  have h1 : Segment (p (endpoint i).1) (p (endpoint i).2) x := by
    rcases ei with e|e
    · simpa only [e] using hab
    · rw [e]
      exact (segment_swap _ _ _).mp hab
  have h2 : Segment (p (endpoint j).1) (p (endpoint j).2) x := by
    rcases ej with e|e
    · simpa only [e] using hcd
    · rw [e]
      exact (segment_swap _ _ _).mp hcd
  obtain ⟨w,hi,hj,_⟩ := meets i j x ne h1 h2
  exact Finset.disjoint_left.mp r (E ▸ hi) (F ▸ hj)

include edgeList in
theorem off_from_lists (p : V→Point)
    (h : ∀ i v,v∉ends endpoint i →
      ¬Segment (p (endpoint i).1) (p (endpoint i).2) (p v)) :
    OffEdges G p := by
  intro a b c e ca cb he
  obtain ⟨i,ei⟩ := edgeList a b e
  have no : c∉ends endpoint i := by
    rcases ei with ei|ei <;> unfold ends <;> rw [ei] <;> simp [ca,cb]
  apply h i c no
  rcases ei with ei|ei
  · rw [ei]; exact he
  · rw [ei]; exact (segment_swap _ _ _).mp he

end Lists

def aff (x y r s : ℝ) (p : Point) : Point := (x+r*p.1,y+s*p.2)

theorem aff_injective (x y : ℝ) {r s : ℝ} (r0 : r≠0) (h : s≠0) : Function.Injective (aff x y r s) := by
  intro a b e
  have A := congrArg Prod.fst e
  have B := congrArg Prod.snd e
  change x+r*a.1=x+r*b.1 at A
  change y+s*a.2=y+s*b.2 at B
  apply Prod.ext (mul_left_cancel₀ r0 (by linarith))
  apply (mul_left_cancel₀ h)
  linarith

theorem aff_mix (x y r s : ℝ) (a b : Point) (t : ℝ) :
    Mix (aff x y r s a) (aff x y r s b) t=aff x y r s (Mix a b t) := by
  apply Prod.ext <;> simp [aff,Mix] <;> ring

theorem aff_segment_pull {x y r s : ℝ} {a b p : Point}
    (h : Segment (aff x y r s a) (aff x y r s b) p) :
    ∃ z,Segment a b z ∧ p=aff x y r s z := by
  obtain ⟨t,t0,t1,e⟩ := h
  exact ⟨Mix a b t,⟨t,t0,t1,rfl⟩,e.trans (aff_mix _ _ _ _ _ _ _)⟩

theorem aff_independent {G : SimpleGraph V} {p : V→Point}
    (ok : IndependentDrawing G p) (x y : ℝ) {r s : ℝ} (nr : r≠0) (ns : s≠0) :
    IndependentDrawing G (fun a=>aff x y r s (p a)) := by
  intro a b c d ab cd ac ad bc bd
  rintro ⟨i,h1,h2⟩
  obtain ⟨u,hu,ue⟩ := aff_segment_pull h1
  obtain ⟨v,hv,ve⟩ := aff_segment_pull h2
  have t := aff_injective x y nr ns (ue.symm.trans ve)
  exact ok a b c d ab cd ac ad bc bd ⟨u,hu,t.symm ▸ hv⟩

theorem aff_off {G : SimpleGraph V} {p : V→Point}
    (ok : OffEdges G p) (x y : ℝ) {r s : ℝ} (nr : r≠0) (ns : s≠0) :
    OffEdges G (fun a=>aff x y r s (p a)) := by
  intro a b c e ca cb h
  obtain ⟨u,hu,equ⟩ := aff_segment_pull h
  have q := aff_injective x y nr ns equ
  exact ok a b c e ca cb (q.symm ▸ hu)

theorem segment_x_bounds {a b p : Point} {lo hi : ℝ}
    (h : Segment a b p) (a0 : lo≤a.1) (b0 : lo≤b.1) (a1 : a.1≤hi) (b1 : b.1≤hi) :
    lo≤p.1 ∧ p.1≤hi := by
  obtain ⟨t,t0,t1,rfl⟩ := h
  change lo≤(1-t)*a.1+t*b.1 ∧ (1-t)*a.1+t*b.1≤hi
  have t2 : 0≤1-t := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left a0 t2,mul_le_mul_of_nonneg_left b0 t0]
  · linarith [mul_le_mul_of_nonneg_left a1 t2,mul_le_mul_of_nonneg_left b1 t0]

theorem segment_y_bounds {a b p : Point} {lo hi : ℝ}
    (h : Segment a b p) (a0 : lo≤a.2) (b0 : lo≤b.2) (a1 : a.2≤hi) (b1 : b.2≤hi) :
    lo≤p.2 ∧ p.2≤hi := by
  obtain ⟨t,t0,t1,rfl⟩ := h
  change lo≤(1-t)*a.2+t*b.2 ∧ (1-t)*a.2+t*b.2≤hi
  have t2 : 0≤1-t := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left a0 t2,mul_le_mul_of_nonneg_left b0 t0]
  · linarith [mul_le_mul_of_nonneg_left a1 t2,mul_le_mul_of_nonneg_left b1 t0]

theorem y_at_a {a b p : Point} (h : Segment a b p) (ne : a.2≠b.2)
    (eq : p.2=a.2) : p=a := by
  obtain ⟨t,t0,t1,rfl⟩ := h
  change (1-t)*a.2+t*b.2=a.2 at eq
  have z : t*(a.2-b.2)=0 := by linarith
  have Z := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne)
  change Mix a b t=a
  simp [Mix,Z]

theorem y_at_b {a b p : Point} (h : Segment a b p) (ne : a.2≠b.2)
    (eq : p.2=b.2) : p=b :=
  y_at_a ((segment_swap _ _ _).mp h) ne.symm eq

#print axioms independent_from_lists
#print axioms aff_independent
end PlaneDiagram
