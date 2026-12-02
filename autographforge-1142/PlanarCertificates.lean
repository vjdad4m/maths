import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A generic verified checker for a straight-line drawing certificate. -/
namespace PlanarCertificates
open Finset
variable {V E : Type*} [DecidableEq V]
variable (posZ : V→ℤ×ℤ) (endsPair : E→V×V)

def ends (i : E) : Finset V := {(endsPair i).1,(endsPair i).2}

def zDet (a b c : V) : ℤ :=
  ((posZ b).1-(posZ a).1)*((posZ c).2-(posZ a).2) -
  ((posZ b).2-(posZ a).2)*((posZ c).1-(posZ a).1)

def ZSide (i j : E) : Prop :=
  let v := (zDet posZ) (endsPair i).1 (endsPair i).2 (endsPair j).1
  let w := (zDet posZ) (endsPair i).1 (endsPair i).2 (endsPair j).2
  (0<v ∧ 0<w) ∨ (v<0 ∧ w<0)

instance (i j : E) : Decidable ((ZSide posZ endsPair) i j) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

abbrev Point := ℝ×ℝ
def pos (v : V) : Point := ((posZ v).1,(posZ v).2)

private def det (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

omit [DecidableEq V] in
private theorem det_pos_z (a b c : V) : det ((pos posZ) a) ((pos posZ) b) ((pos posZ) c) = ((zDet posZ) a b c : ℝ) := by
  simp [det,pos,zDet]

private def mix (a b : Point) (t : ℝ) : Point :=
  ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)

private theorem det_mix (a b c d : Point) (t : ℝ) :
    det a b (mix c d t)=(1-t)*det a b c+t*det a b d := by
  simp [det,mix]
  ring

private theorem det_start (a b : Point) : det a b a=0 := by simp [det]
private theorem det_end (a b : Point) : det a b b=0 := by simp [det]; ring
private theorem det_swap (a b c : Point) : det b a c = - det a b c := by simp [det]; ring

/-- The entire closed real segment, not a discrete sample. -/
def Segment (a b p : Point) : Prop := ∃ t : ℝ, 0≤t ∧ t≤1 ∧ p=mix a b t

theorem segment_swap (a b p : Point) : Segment a b p ↔ Segment b a p := by
  have hh (c d : Point) : Segment c d p → Segment d c p := by
    rintro ⟨t,h₁,h₂,rfl⟩
    change ∃ v, _ ∧ _ ∧ mix c d t=mix d c v
    refine ⟨1-t,by linarith,by linarith,?_⟩
    simp [mix]
    constructor <;> ring
  exact ⟨hh a b,hh b a⟩

private theorem segment_det {a b p : Point} (h : Segment a b p) : det a b p=0 := by
  obtain ⟨t,_,_,rfl⟩ := h
  simp [det_mix,det_start,det_end]

private theorem same_side_no_intersection {a b c d p : Point}
    (h : (0<det a b c ∧ 0<det a b d) ∨ (det a b c<0 ∧ det a b d<0))
    (h₁ : Segment a b p) (h₂ : Segment c d p) : False := by
  have hz := segment_det h₁
  obtain ⟨t,ht,ht',rfl⟩ := h₂
  change det a b (mix c d t)=0 at hz
  rw [det_mix] at hz
  have hsum (u v : ℝ) (hu : 0<u) (hv : 0<v) : 0 < (1-t)*u+t*v := by
    by_cases h : t=0
    · simpa [h] using hu
    · have hpos : 0<t := lt_of_le_of_ne ht (Ne.symm h)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hu.le) (mul_pos hpos hv)
  rcases h with hp|hn
  · have := hsum _ _ hp.1 hp.2
    linarith
  · have := hsum (-det a b c) (-det a b d) (by linarith [hn.1]) (by linarith [hn.2])
    linarith

variable
  (distinct_ends : ∀ i : E,(endsPair i).1 ≠ (endsPair i).2)
  (ends_injective : Function.Injective (ends endsPair))
  (coordinate_nondegenerate : ∀ i : E,∀ v : V,
    v∉ends endsPair i → zDet posZ (endsPair i).1 (endsPair i).2 v ≠ 0)
  (coordinate_separation : ∀ i j : E,Disjoint (ends endsPair i) (ends endsPair j) →
    ZSide posZ endsPair i j ∨ ZSide posZ endsPair j i)
  (posZ_injective : Function.Injective posZ)

def OnEdge (i : E) (p : Point) : Prop := Segment ((pos posZ) (endsPair i).1) ((pos posZ) (endsPair i).2) p

include distinct_ends coordinate_nondegenerate in
private theorem orient_edge (i : E) {x : V} (hx : x∈(ends endsPair) i) :
    ∃ z, x≠z ∧ (ends endsPair) i={x,z} ∧ (∀ p, (OnEdge posZ endsPair) i p ↔ Segment ((pos posZ) x) ((pos posZ) z) p) ∧
      (∀ w, w∉(ends endsPair) i → det ((pos posZ) x) ((pos posZ) z) ((pos posZ) w) ≠0) := by
  simp only [ends,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · refine ⟨_,distinct_ends i,rfl,?_,?_⟩
    · intro p; rfl
    · intro w hw
      have hh := coordinate_nondegenerate i w hw
      rw [det_pos_z]
      exact_mod_cast hh
  · refine ⟨_,(distinct_ends i).symm,pair_comm _ _,?_,?_⟩
    · intro p
      exact segment_swap _ _ _
    · intro w hw
      have hh := coordinate_nondegenerate i w hw
      rw [det_swap,det_pos_z,neg_ne_zero]
      exact_mod_cast hh

include distinct_ends ends_injective coordinate_nondegenerate coordinate_separation in
/-- Edges meet only at a graph vertex they share. -/
theorem drawing_edges (i j : E) (hne : i≠j) (p : Point) (hi : (OnEdge posZ endsPair) i p) (hj : (OnEdge posZ endsPair) j p) :
    ∃ x∈(ends endsPair) i, x∈(ends endsPair) j ∧ p=(pos posZ) x := by
  by_cases hd : Disjoint ((ends endsPair) i) ((ends endsPair) j)
  · have rs (a b : E) (h : (ZSide posZ endsPair) a b) :
        (0<det ((pos posZ) (endsPair a).1) ((pos posZ) (endsPair a).2) ((pos posZ) (endsPair b).1) ∧
         0<det ((pos posZ) (endsPair a).1) ((pos posZ) (endsPair a).2) ((pos posZ) (endsPair b).2)) ∨
        (det ((pos posZ) (endsPair a).1) ((pos posZ) (endsPair a).2) ((pos posZ) (endsPair b).1)<0 ∧
         det ((pos posZ) (endsPair a).1) ((pos posZ) (endsPair a).2) ((pos posZ) (endsPair b).2)<0) := by
      unfold ZSide at h
      simp only [det_pos_z]
      exact_mod_cast h
    rcases coordinate_separation i j hd with h|h
    · exact (same_side_no_intersection (rs i j h) hi hj).elim
    · exact (same_side_no_intersection (rs j i h) hj hi).elim
  · obtain ⟨x,hxi,hxj⟩ := not_disjoint_iff.mp hd
    refine ⟨x,hxi,hxj,?_⟩
    obtain ⟨u,_,ei,si,di⟩ := orient_edge posZ endsPair distinct_ends coordinate_nondegenerate i hxi
    obtain ⟨v,hxv,ej,sj,_⟩ := orient_edge posZ endsPair distinct_ends coordinate_nondegenerate j hxj
    have hv : v∉(ends endsPair) i := by
      rw [ei]
      simp only [mem_insert,mem_singleton]
      intro hh
      rcases hh with h|h
      · exact hxv h.symm
      · exact hne (ends_injective (ei.trans (by rw [ej,h])))
    have hz := segment_det ((si p).mp hi)
    obtain ⟨t,_,_,rfl⟩ := (sj p).mp hj
    change det ((pos posZ) x) ((pos posZ) u) (mix ((pos posZ) x) ((pos posZ) v) t)=0 at hz
    change mix ((pos posZ) x) ((pos posZ) v) t=(pos posZ) x
    rw [det_mix,det_start,mul_zero,zero_add] at hz
    have ht : t=0 := (mul_eq_zero.mp hz).resolve_right (di v hv)
    simp [mix,ht]

include distinct_ends ends_injective coordinate_nondegenerate coordinate_separation posZ_injective in
/-- Every placed vertex is distinct and a vertex not incident with an edge
lies off that edge. Together with drawing_edges this is a planar drawing. -/
theorem explicit_planar_drawing :
    Function.Injective (pos posZ) ∧
    (∀ i v, v∉(ends endsPair) i → ¬(OnEdge posZ endsPair) i ((pos posZ) v)) ∧
    (∀ i j p, i≠j → (OnEdge posZ endsPair) i p → (OnEdge posZ endsPair) j p →
      ∃ x∈(ends endsPair) i, x∈(ends endsPair) j ∧ p=(pos posZ) x) := by
  refine ⟨?_,?_,fun i j p ne hi hj => drawing_edges posZ endsPair distinct_ends ends_injective coordinate_nondegenerate coordinate_separation i j ne p hi hj⟩
  · intro x y he
    apply posZ_injective
    have e1 : ((posZ x).1 : ℝ)=((posZ y).1 : ℝ) := congrArg Prod.fst he
    have e2 : ((posZ x).2 : ℝ)=((posZ y).2 : ℝ) := congrArg Prod.snd he
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  · intro i v hv hh
    have hz := segment_det hh
    rw [det_pos_z] at hz
    exact coordinate_nondegenerate i v hv (by exact_mod_cast hz)




def StraightLinePlanar : Prop :=
  ∃ place : V → Point, Function.Injective place ∧
  (∀ i v, v∉(ends endsPair) i → ¬Segment (place (endsPair i).1) (place (endsPair i).2) (place v)) ∧
  (∀ i j p, i≠j →
    Segment (place (endsPair i).1) (place (endsPair i).2) p →
    Segment (place (endsPair j).1) (place (endsPair j).2) p →
    ∃ x∈(ends endsPair) i, x∈(ends endsPair) j ∧ p=place x)

include distinct_ends ends_injective coordinate_nondegenerate coordinate_separation posZ_injective in
theorem certify :
    StraightLinePlanar endsPair :=
  ⟨pos posZ, explicit_planar_drawing posZ endsPair distinct_ends ends_injective
    coordinate_nondegenerate coordinate_separation posZ_injective⟩

#print axioms certify
end PlanarCertificates
