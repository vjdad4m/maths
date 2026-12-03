import CyclicParabolaLabels
import Mathlib.Combinatorics.SimpleGraph.Basic

open scoped unitInterval
open SimpleGraph
namespace LapComplement

/-- A topological drawing using distinct vertex points and embedded edge arcs.
Opposite orientations use the same arc in reverse. Each open edge misses every
vertex, and distinct undirected edges have disjoint open arcs. -/
structure PlaneDrawing {U : Type*} (G : SimpleGraph U) where
  pos : U → Plane
  pos_injective : Function.Injective pos
  arc : ∀ a b, G.Adj a b → Path (pos a) (pos b)
  embedded : ∀ a b (e : G.Adj a b), Topology.IsEmbedding (arc a b e)
  reverse_arc : ∀ a b (e : G.Adj a b), arc b a e.symm = (arc a b e).symm
  avoids_vertex : ∀ a b (e : G.Adj a b) (v : U) (s : I),
    0 < (s : ℝ) → (s : ℝ) < 1 → arc a b e s ≠ pos v
  interiors : ∀ a b c d (e : G.Adj a b) (f : G.Adj c d) (s t : I),
    0 < (s : ℝ) → (s : ℝ) < 1 → 0 < (t : ℝ) → (t : ℝ) < 1 →
    arc a b e s = arc c d f t → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

/-- Usual planar-graph predicate, allowing arbitrary embedded arcs. -/
def Planar {U : Type*} (G : SimpleGraph U) : Prop := Nonempty (PlaneDrawing G)

noncomputable def planeMix (a b : Plane) (s : ℝ) : Plane :=
  ((1-s)*a.1+s*b.1, (1-s)*a.2+s*b.2)

noncomputable def segmentPath (a b : Plane) : Path a b where
  toFun t := planeMix a b t
  continuous_toFun := by unfold planeMix; fun_prop
  source' := by simp [planeMix]
  target' := by simp [planeMix]

theorem segment_injective_of_distinct {a b : Plane} (ne : a≠b) :
    Function.Injective (segmentPath a b) := by
  intro s t h
  by_contra e
  have st : (s:ℝ)-(t:ℝ)≠0 := sub_ne_zero.mpr (fun z=>e (Subtype.ext z))
  apply ne
  have p (x y : ℝ) (hz : (1-(s:ℝ))*x+s*y=(1-(t:ℝ))*x+t*y) : x=y := by
    have d : ((s:ℝ)-(t:ℝ))*(y-x)=0 := by linear_combination hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left st)).symm
  exact Prod.ext (p _ _ (congrArg Prod.fst h)) (p _ _ (congrArg Prod.snd h))

theorem lineDet_mix (a b c d : Plane) (s : ℝ) :
    lineDet a b (planeMix c d s)=(1-s)*lineDet a b c+s*lineDet a b d := by
  unfold lineDet planeMix
  ring

theorem lineDet_on (a b : Plane) (s : ℝ) : lineDet a b (planeMix a b s)=0 := by
  rw [lineDet_mix]
  unfold lineDet
  ring

theorem mix_in_half_open {l u x y s : ℝ} (xl : l≤x) (yl : l≤y) (xu : x<u) (yu : y<u)
    (hs : 0≤s) (ht : s≤1) : l≤(1-s)*x+s*y ∧ (1-s)*x+s*y<u := by
  have ta : 0≤1-s := by linarith only [ht]
  have low := add_nonneg (mul_nonneg ta (sub_nonneg.mpr xl)) (mul_nonneg hs (sub_nonneg.mpr yl))
  have top1 := mul_nonneg ta (sub_nonneg.mpr xu.le)
  have top2 := mul_nonneg hs (sub_nonneg.mpr yu.le)
  refine ⟨by linarith only [low],?_⟩
  by_cases z : s=0
  · simpa only [z,sub_zero,one_mul,zero_mul,add_zero] using xu
  · have nz : 0<s := lt_of_le_of_ne hs (Ne.symm z)
    have top := add_pos_of_nonneg_of_pos top1 (mul_pos nz (sub_pos.mpr yu))
    linarith only [top]

theorem half_open_bands_disjoint {stride c d : ℕ}
    {x : ℝ} (hc : (c*stride:ℕ)≤x) (hc' : x<((c+1)*stride:ℕ))
    (hd : (d*stride:ℕ)≤x) (hd' : x<((d+1)*stride:ℕ)) : c=d := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with a|b
  · have m : (c+1)*stride≤d*stride := Nat.mul_le_mul_right _ (by omega)
    have M : (((c+1)*stride:ℕ):ℝ)≤((d*stride:ℕ):ℝ) := by exact_mod_cast m
    exact (not_le_of_gt hc') (M.trans hd)
  · have m : (d+1)*stride≤c*stride := Nat.mul_le_mul_right _ (by omega)
    have M : (((d+1)*stride:ℕ):ℝ)≤((c*stride:ℕ):ℝ) := by exact_mod_cast m
    exact (not_le_of_gt hd') (M.trans hc)

#print axioms half_open_bands_disjoint
end LapComplement
