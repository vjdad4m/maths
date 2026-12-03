import StraightSegmentLayout

open scoped unitInterval
open SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def weakSeparates (a b c d : Plane) : Prop :=
  (0≤lineDet a b c ∧ 0≤lineDet a b d ∧ (0<lineDet a b c ∨ 0<lineDet a b d)) ∨
    (lineDet a b c≤0 ∧ lineDet a b d≤0 ∧ (lineDet a b c<0 ∨ lineDet a b d<0))

theorem weak_separation_no_cross {a b c d : Plane} (sep : weakSeparates a b c d)
    (s t : ℝ) (ht : 0<t) (ht' : t<1) : planeMix a b s≠planeMix c d t := by
  intro eq
  have z := lineDet_on a b s
  rw [eq,lineDet_mix] at z
  have hp : 0<1-t := sub_pos.mpr ht'
  rcases sep with ⟨le1,le2,p1|p2⟩|⟨le1,le2,p1|p2⟩
  · exact (add_pos_of_pos_of_nonneg (mul_pos hp p1) (mul_nonneg ht.le le2)).ne' z
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg hp.le le1) (mul_pos ht p2)).ne' z
  · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hp p1) (mul_nonpos_of_nonneg_of_nonpos ht.le le2)).ne z
  · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hp.le le1) (mul_neg_of_pos_of_neg ht p2)).ne z

theorem open_segment_ne_left {a b : Plane} (ne : a≠b) {s : ℝ} (p : 0<s) (q : s<1) :
    planeMix a b s≠a := by
  intro e
  have h : segmentPath a b ⟨s,p.le,q.le⟩=segmentPath a b 0 := by
    change planeMix a b s=planeMix a b 0
    simpa [planeMix] using e
  have eq := congrArg Subtype.val (segment_injective_of_distinct ne h)
  exact p.ne' eq

theorem open_segment_ne_right {a b : Plane} (ne : a≠b) {s : ℝ} (p : 0<s) (q : s<1) :
    planeMix a b s≠b := by
  intro e
  have h : segmentPath a b ⟨s,p.le,q.le⟩=segmentPath a b 1 := by
    change planeMix a b s=planeMix a b 1
    simpa [planeMix] using e
  have eq := congrArg Subtype.val (segment_injective_of_distinct ne h)
  exact q.ne eq

end LapComplement
