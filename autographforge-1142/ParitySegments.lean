import PlanarCertificates
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp

/-! A parity equation for each pair of disjoint segments. The equation uses
only their horizontal order and whether each endpoint is above the other line. -/
namespace ParitySegments
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
open PlanarCertificates Set

abbrev P := Point
abbrev F := ZMod 2

def height (a b : P) (x : ℝ) : ℝ :=
  a.2 + ((x-a.1)/(b.1-a.1))*(b.2-a.2)

private theorem height_begin (a b : P) : height a b a.1=a.2 := by simp [height]
private theorem height_end (a b : P) (h : a.1≠b.1) : height a b b.1=b.2 := by
  have n : b.1-a.1≠0 := sub_ne_zero.mpr h.symm
  simp [height,n]

private theorem height_swap (a b : P) (h : a.1≠b.1) (x : ℝ) :
    height a b x=height b a x := by
  have A : b.1-a.1≠0 := sub_ne_zero.mpr h.symm
  have B : a.1-b.1≠0 := sub_ne_zero.mpr h
  unfold height
  field_simp
  ring

def Between (a b : ℝ) (x : ℝ) : Prop := min a b < x ∧ x < max a b
instance (a b x : ℝ) : Decidable (Between a b x) := inferInstanceAs (Decidable (_ ∧ _))

def inter (a b : P) (x : P) : F := if Between a.1 b.1 x.1 then 1 else 0
def term (a b : P) (x : P) : F :=
  if Between a.1 b.1 x.1 ∧ height a b x.1 < x.2 then 1 else 0

@[simp] theorem inter_swap (a b x : P) : inter b a x=inter a b x := by
  simp [inter,Between,min_comm b.1 a.1,max_comm b.1 a.1]

theorem term_swap (a b x : P) (h : a.1≠b.1) : term b a x=term a b x := by
  simp [term,Between,min_comm b.1 a.1,max_comm b.1 a.1,←height_swap a b h]

private theorem segment_at (a b : P) (ab : a.1<b.1) {x : ℝ}
    (hx : x∈Icc a.1 b.1) : Segment a b (x,height a b x) := by
  let t := (x-a.1)/(b.1-a.1)
  have pos : 0<b.1-a.1 := sub_pos.mpr ab
  have nd : b.1-a.1≠0 := ne_of_gt pos
  refine ⟨t,div_nonneg (sub_nonneg.mpr hx.1) pos.le,(div_le_iff₀ pos).mpr (by linarith [hx.2]),?_⟩
  apply Prod.ext
  · change x = (1-t)*a.1+t*b.1
    dsimp [t]
    field_simp
    ring
  · change height a b x=(1-t)*a.2+t*b.2
    unfold height
    change a.2+t*(b.2-a.2)=(1-t)*a.2+t*b.2
    ring

private theorem height_ne (a b c d : P) (ab : a.1<b.1) (cd : c.1<d.1)
    (cross : ¬∃ x,Segment a b x ∧ Segment c d x) {x : ℝ}
    (hx : x∈Icc a.1 b.1) (hy : x∈Icc c.1 d.1) :
    height a b x≠height c d x := by
  intro e
  exact cross ⟨(x,height a b x),segment_at a b ab hx,e.symm ▸ segment_at c d cd hy⟩

private theorem sign_same (a b c d : P) (ab : a.1<b.1) (cd : c.1<d.1)
    (cross : ¬∃ x,Segment a b x ∧ Segment c d x) {x y : ℝ}
    (X : x∈Icc a.1 b.1 ∧ x∈Icc c.1 d.1) (Y : y∈Icc a.1 b.1 ∧ y∈Icc c.1 d.1) :
    height a b x<height c d x ↔ height a b y<height c d y := by
  let g (t : ℝ) := height c d t-height a b t
  have cont : Continuous g := by unfold g height; fun_prop
  have ordered {u v : ℝ} (le : u≤v)
      (U : u∈Icc a.1 b.1 ∧ u∈Icc c.1 d.1) (V : v∈Icc a.1 b.1 ∧ v∈Icc c.1 d.1) :
      0<g u ↔ 0<g v := by
    have noRoot : ¬0∈g '' Icc u v := by
      rintro ⟨t,ts,et⟩
      have A : t∈Icc a.1 b.1 := ⟨U.1.1.trans ts.1,ts.2.trans V.1.2⟩
      have B : t∈Icc c.1 d.1 := ⟨U.2.1.trans ts.1,ts.2.trans V.2.2⟩
      exact height_ne a b c d ab cd cross A B (by dsimp [g] at et; linarith)
    refine ⟨fun h=>?_,fun h=>?_⟩ <;> by_contra! neg
    · exact noRoot (intermediate_value_Icc' le cont.continuousOn ⟨neg,h.le⟩)
    · exact noRoot (intermediate_value_Icc le cont.continuousOn ⟨neg,h.le⟩)
  have eq : 0<g x ↔ 0<g y := by
    rcases le_total x y with h|h
    · exact ordered h X Y
    · exact (ordered h Y X).symm
  simpa only [g,sub_pos] using eq

private theorem bit_complement (A B : Prop) [Decidable A] [Decidable B] (h : A↔¬B) :
    (if A then (1:F) else 0)+(if B then 1 else 0)+1=0 := by
  by_cases a:A <;> by_cases b:B <;> simp_all <;> decide

private theorem bit_equal (A B : Prop) [Decidable A] [Decidable B] (h : A↔B) :
    (if A then (1:F) else 0)+(if B then 1 else 0)=0 := by
  by_cases a:A <;> by_cases b:B <;> simp_all <;> decide

theorem ordered_pair (a b c d : P)
    (ab : a.1<b.1) (cd : c.1<d.1)
    (ac : a.1≠c.1) (ad : a.1≠d.1) (bc : b.1≠c.1) (bd : b.1≠d.1)
    (cross : ¬∃ x,Segment a b x ∧ Segment c d x) :
    term a b c + term a b d + term c d a + term c d b + inter c d a + inter c d b=0 := by
  have S {x y : ℝ} (xa : a.1≤x) (xb : x≤b.1) (xc : c.1≤x) (xd : x≤d.1)
      (ya : a.1≤y) (yb : y≤b.1) (yc : c.1≤y) (yd : y≤d.1) :=
    sign_same a b c d ab cd cross ⟨⟨xa,xb⟩,⟨xc,xd⟩⟩ ⟨⟨ya,yb⟩,⟨yc,yd⟩⟩
  rcases lt_or_gt_of_ne ac with AC|CA
  · rcases lt_or_gt_of_ne bc with BC|CB
    · simp [term,inter,Between,min_eq_left ab.le,max_eq_right ab.le,
        min_eq_left cd.le,max_eq_right cd.le,not_lt_of_ge BC.le,
        not_lt_of_ge (BC.trans cd).le,not_lt_of_ge AC.le]
    · rcases lt_or_gt_of_ne bd with BD|DB
      · have sign := S AC.le CB.le le_rfl cd.le ab.le le_rfl CB.le BD.le
        rw [height_begin c d,height_end a b ab.ne] at sign
        have ne := height_ne a b c d ab cd cross (x:=b.1) ⟨ab.le,le_rfl⟩ ⟨CB.le,BD.le⟩
        rw [height_end a b ab.ne] at ne
        have alt : height a b c.1<c.2 ↔ ¬height c d b.1<b.2 :=
          sign.trans ⟨fun h t=>asymm h t,fun h=>lt_of_le_of_ne (le_of_not_gt h) ne⟩
        simpa [term,inter,Between,min_eq_left ab.le,max_eq_right ab.le,min_eq_left cd.le,
          max_eq_right cd.le,AC,CB,BD,not_lt_of_ge BD.le,not_lt_of_ge AC.le] using
          bit_complement _ _ alt
      · have sign := S AC.le CB.le le_rfl cd.le (AC.trans cd).le DB.le cd.le le_rfl
        rw [height_begin c d,height_end c d cd.ne] at sign
        simpa [term,inter,Between,min_eq_left ab.le,max_eq_right ab.le,min_eq_left cd.le,
          max_eq_right cd.le,AC,CB,DB,AC.trans cd,not_lt_of_ge AC.le,not_lt_of_ge DB.le] using
          bit_equal _ _ sign
  · rcases lt_or_gt_of_ne ad with AD|DA
    · rcases lt_or_gt_of_ne bd with BD|DB
      · have sign := S le_rfl ab.le CA.le AD.le ab.le le_rfl (CA.trans ab).le BD.le
        rw [height_begin a b,height_end a b ab.ne] at sign
        have A := height_ne a b c d ab cd cross (x:=a.1) ⟨le_rfl,ab.le⟩ ⟨CA.le,AD.le⟩
        have B := height_ne a b c d ab cd cross (x:=b.1) ⟨ab.le,le_rfl⟩ ⟨(CA.trans ab).le,BD.le⟩
        rw [height_begin a b] at A
        rw [height_end a b ab.ne] at B
        have alt : height c d a.1<a.2 ↔ height c d b.1<b.2 := by
          apply Iff.trans _ (Iff.trans (not_congr sign) _)
          · exact ⟨fun h t=>asymm h t,fun h=>lt_of_le_of_ne (le_of_not_gt h) A.symm⟩
          · exact ⟨fun h=>lt_of_le_of_ne (le_of_not_gt h) B.symm,fun h t=>asymm h t⟩
        have two : (1:F)+1=0 := by decide
        have h := bit_equal _ _ alt
        simp [term,inter,Between,min_eq_left ab.le,max_eq_right ab.le,min_eq_left cd.le,
          max_eq_right cd.le,CA,AD,BD,CA.trans ab,not_lt_of_ge CA.le,not_lt_of_ge BD.le,h,add_assoc,two]
      · have sign := S le_rfl ab.le CA.le AD.le AD.le DB.le cd.le le_rfl
        rw [height_begin a b,height_end c d cd.ne] at sign
        have ne := height_ne a b c d ab cd cross (x:=a.1) ⟨le_rfl,ab.le⟩ ⟨CA.le,AD.le⟩
        rw [height_begin a b] at ne
        have alt : height a b d.1<d.2 ↔ ¬height c d a.1<a.2 :=
          sign.symm.trans ⟨fun h t=>asymm h t,fun h=>lt_of_le_of_ne (le_of_not_gt h) ne⟩
        simpa [term,inter,Between,min_eq_left ab.le,max_eq_right ab.le,min_eq_left cd.le,
          max_eq_right cd.le,CA,AD,DB,not_lt_of_ge CA.le,not_lt_of_ge DB.le] using
          bit_complement _ _ alt
    · simp [term,inter,Between,min_eq_left ab.le,max_eq_right ab.le,min_eq_left cd.le,
        max_eq_right cd.le,not_lt_of_ge (cd.trans DA).le,not_lt_of_ge DA.le,
        not_lt_of_ge (DA.trans ab).le]

theorem independent_pair (a b c d : P)
    (ab : a.1≠b.1) (cd : c.1≠d.1)
    (ac : a.1≠c.1) (ad : a.1≠d.1) (bc : b.1≠c.1) (bd : b.1≠d.1)
    (cross : ¬∃ x,Segment a b x ∧ Segment c d x) :
    term a b c + term a b d + term c d a + term c d b + inter c d a + inter c d b=0 := by
  have first {x} := (segment_swap a b x)
  have second {x} := (segment_swap c d x)
  rcases lt_or_gt_of_ne ab with AB|BA <;> rcases lt_or_gt_of_ne cd with CD|DC
  · exact ordered_pair a b c d AB CD ac ad bc bd cross
  · have H := ordered_pair a b d c AB DC ad ac bd bc
      (fun ⟨x,xe,ye⟩=>cross ⟨x,xe,second.mpr ye⟩)
    rw [term_swap c d _ cd,term_swap c d _ cd,inter_swap c d a,inter_swap c d b] at H
    simpa only [add_comm (term a b d) (term a b c)] using H
  · have H := ordered_pair b a c d BA CD bc bd ac ad
      (fun ⟨x,xe,ye⟩=>cross ⟨x,first.mpr xe,ye⟩)
    rw [term_swap a b _ ab,term_swap a b _ ab] at H
    simpa [add_assoc,add_left_comm,add_comm] using H
  · have H := ordered_pair b a d c BA DC bd bc ad ac
      (fun ⟨x,xe,ye⟩=>cross ⟨x,first.mpr xe,second.mpr ye⟩)
    rw [term_swap a b _ ab,term_swap a b _ ab,term_swap c d _ cd,term_swap c d _ cd,
      inter_swap c d a,inter_swap c d b] at H
    simpa [add_assoc,add_left_comm,add_comm] using H

#print axioms independent_pair
end
end ParitySegments
