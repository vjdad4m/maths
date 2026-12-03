import PlanarBandLayout

open scoped unitInterval
open SimpleGraph
namespace LapComplement

variable {V : Type*} {G : SimpleGraph V} (L : CyclicBandLayout G)

theorem CyclicBandLayout.distinct_edge_points {a b : V} (e : G.Adj a b) :
    L.point a≠L.point b := fun h=>e.ne (L.point_injective h)

theorem CyclicBandLayout.open_segment_avoids_vertex {a b : V} (e : G.Adj a b)
    (v : V) (s : I) (hs : 0<(s:ℝ)) (ht : (s:ℝ)<1) :
    segmentPath (L.point a) (L.point b) s≠L.point v := by
  intro meet
  let arc := segmentPath (L.point a) (L.point b)
  have inj := segment_injective_of_distinct (L.distinct_edge_points e)
  by_cases va : v=a
  · subst v
    have h : s=0 := inj (meet.trans arc.source.symm)
    subst s
    norm_num at hs
  by_cases vb : v=b
  · subst v
    have h : s=1 := inj (meet.trans arc.target.symm)
    subst s
    norm_num at ht
  have P := L.mix_in_band e s
  change planeMix (L.point a) (L.point b) s=L.point v at meet
  rw [meet] at P
  have Q := L.point_in_band v
  have bnd : L.band v=L.band a := half_open_bands_disjoint Q.1 Q.2 P.1 P.2
  have eq := congrArg (lineDet (L.point a) (L.point b)) meet
  rw [lineDet_on] at eq
  rcases L.supports e with h|h
  · exact (ne_of_gt ((h v bnd).2 va vb)) eq.symm
  · exact (ne_of_lt ((h v bnd).2 va vb)) eq.symm

theorem different_edges_has_outside {a b c d : V} (cd : c≠d)
    (diff : ¬((a=c ∧ b=d) ∨ (a=d ∧ b=c))) :
    (c≠a ∧ c≠b) ∨ (d≠a ∧ d≠b) := by
  by_contra! h
  have hC : c=a ∨ c=b := by by_cases ca : c=a; exact Or.inl ca; exact Or.inr (h.1 ca)
  have hD : d=a ∨ d=b := by by_cases da : d=a; exact Or.inl da; exact Or.inr (h.2 da)
  rcases hC with rfl|rfl <;> rcases hD with rfl|rfl <;> first | exact cd rfl | exact diff (by simp)

theorem positive_band_mix_pos {u v t : ℝ} (u0 : 0≤u) (v0 : 0≤v)
    (pos : 0<u ∨ 0<v) (t0 : 0<t) (t1 : t<1) : 0<(1-t)*u+t*v := by
  have k := sub_pos.mpr t1
  rcases pos with p|p
  · exact add_pos_of_pos_of_nonneg (mul_pos k p) (mul_nonneg t0.le v0)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg k.le u0) (mul_pos t0 p)

theorem negative_band_mix_neg {u v t : ℝ} (u0 : u≤0) (v0 : v≤0)
    (neg : u<0 ∨ v<0) (t0 : 0<t) (t1 : t<1) : (1-t)*u+t*v<0 := by
  have k := sub_pos.mpr t1
  rcases neg with p|p
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg k p) (mul_nonpos_of_nonneg_of_nonpos t0.le v0)
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos k.le u0) (mul_neg_of_pos_of_neg t0 p)

theorem CyclicBandLayout.interiors_disjoint {a b c d : V} (e : G.Adj a b) (f : G.Adj c d)
    (s t : I) (t0 : 0<(t:ℝ)) (t1 : (t:ℝ)<1)
    (meet : planeMix (L.point a) (L.point b) s=planeMix (L.point c) (L.point d) t) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_contra diff
  have P := L.mix_in_band e s
  have Q := L.mix_in_band f t
  rw [meet] at P
  have cb : L.band c=L.band a := half_open_bands_disjoint Q.1 Q.2 P.1 P.2
  have db := (L.edgeBand f).symm.trans cb
  have out := different_edges_has_outside f.ne diff
  have eq := congrArg (lineDet (L.point a) (L.point b)) meet
  rw [lineDet_on,lineDet_mix] at eq
  rcases L.supports e with h|h
  · exact (ne_of_gt (positive_band_mix_pos (h c cb).1 (h d db).1
      (out.imp (fun q=>(h c cb).2 q.1 q.2) (fun q=>(h d db).2 q.1 q.2)) t0 t1)) eq.symm
  · exact (ne_of_lt (negative_band_mix_neg (h c cb).1 (h d db).1
      (out.imp (fun q=>(h c cb).2 q.1 q.2) (fun q=>(h d db).2 q.1 q.2)) t0 t1)) eq.symm

#print axioms CyclicBandLayout.interiors_disjoint
end LapComplement
