import ParametricClawFreeChain
import RomanDiameter
import EulerianSubcubicTriameter
import Mathlib.Tactic.Linarith

namespace ClawFreeChain
open Finset SimpleGraph CompleteCycle
open CubicAttachment.BranchAssembly
set_option linter.unusedSectionVars false
set_option maxHeartbeats 10000000

private def capMark (v : Fin 7) : ℕ := (#[3,3,2,2,1,1,0] : Array ℕ)[v.val]!
private def diamondMark (v : Fin 4) : ℕ := (#[0,1,1,2] : Array ℕ)[v.val]!

private theorem cap_step : ∀ x y : Fin 7,cap.Adj x y → capMark y≤capMark x+1 := by decide +kernel
private theorem dia_step : ∀ x y : Fin 4,diamond.Adj x y → diamondMark y≤diamondMark x+1 := by decide +kernel

def mark : (m : ℕ) → Arm m → ℕ
  | 0,v=>capMark v
  | _+1,.inl v=>diamondMark v
  | m+1,.inr v=>3+mark m v

def tip : (m : ℕ) → Fin 7 → Arm m
  | 0,v=>v
  | m+1,v=>.inr (tip m v)

theorem tipMark (m : ℕ) (v : Fin 7) : mark m (tip m v)=3*m+capMark v := by
  induction m with
  | zero => simp [tip,mark]
  | succ m ih =>
    change 3+mark m (tip m v)=3*(m+1)+capMark v
    rw [ih]; omega

theorem tipEdge (m : ℕ) {a b : Fin 7} (h : cap.Adj a b) :
    (arm m).Adj (tip m a) (tip m b) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih

theorem mark_port (m : ℕ) : mark m (port m)=0 := by cases m <;> rfl

theorem arm_step (m : ℕ) (x y : Arm m) (e : (arm m).Adj x y) :
    mark m y≤mark m x+1 := by
  induction m with
  | zero => exact cap_step x y e
  | succ m ih =>
    rcases x with x|x <;> rcases y with y|y
    · exact dia_step _ _ e
    · change x=3 ∧ y=port m at e
      obtain ⟨rfl,rfl⟩ := e
      change 3+mark m (port m)≤2+1
      rw [mark_port]
    · change y=3 ∧ x=port m at e
      obtain ⟨rfl,rfl⟩ := e
      change 2≤3+mark m (port m)+1
      omega
    · change 3+mark m y≤3+mark m x+1
      have h := ih _ _ e
      omega

def chainMark (m : ℕ) : Whole m → ℕ
  | .inl a=>3-capMark a
  | .inr b=>4+mark m b

theorem chain_step (m : ℕ) (x y : Whole m) (e : (chain m).Adj x y) :
    chainMark m y≤chainMark m x+1 := by
  rcases x with x|x <;> rcases y with y|y
  · change 3-capMark y≤3-capMark x+1
    have h := cap_step y x (cap.adj_symm e)
    omega
  · change x=6 ∧ y=port m at e
    obtain ⟨rfl,rfl⟩ := e
    change 4+mark m (port m)≤3+1
    rw [mark_port]
  · change y=6 ∧ x=port m at e
    obtain ⟨rfl,rfl⟩ := e
    change 3≤4+mark m (port m)+1
    omega
  · have h := arm_step m _ _ e
    change 4+mark m y≤4+mark m x+1
    omega

theorem height_bound (m : ℕ) (x y : Whole m) :
    chainMark m y≤chainMark m x+(chain m).dist x y := by
  have aux {u v : Whole m} (p : (chain m).Walk u v) :
      chainMark m v≤chainMark m u+p.length := by
    induction p with
    | nil => simp
    | cons e _ ih =>
      have h := chain_step m _ _ e
      rw [Walk.length_cons]
      omega
  obtain ⟨w,eq⟩ := (connected m x y).exists_walk_length_eq_dist
  exact eq ▸ aux w

theorem tri_lower (m : ℕ) : 6*m+15≤triameter (chain m) := by
  let A : Whole m := .inl 0
  let B : Whole m := .inr (tip m 0)
  let C : Whole m := .inr (tip m 1)
  have s : chainMark m A=0 := by rfl
  have hb : chainMark m B=3*m+7 := by
    change 4+mark m (tip m 0)=3*m+7
    rw [tipMark]
    change 4+(3*m+3)=3*m+7
    omega
  have hc : chainMark m C=3*m+7 := by
    change 4+mark m (tip m 1)=3*m+7
    rw [tipMark]
    change 4+(3*m+3)=3*m+7
    omega
  have e : (chain m).Adj B C := tipEdge m (by decide +kernel)
  have first := height_bound m A B
  have third := height_bound m A C
  have v : (chain m).dist B C=1 := dist_eq_one_iff_adj.mpr e
  rw [s,hb] at first
  rw [s,hc] at third
  have low : 6*m+15≤score (chain m) A B C := by unfold score; omega
  unfold triameter
  apply low.trans
  apply le_csSup
  · exact (Set.finite_range (fun s : Whole m×Whole m×Whole m=>score (chain m) s.1 s.2.1 s.2.2)).bddAbove.mono
      (by rintro j ⟨a,b,c,rfl⟩; exact ⟨(a,b,c),rfl⟩)
  · exact ⟨A,B,C,rfl⟩

private def capLabel (v : Fin 7) : ℕ := if v=0 ∨ v=6 then 3 else 0

def armLabel : (m : ℕ) → Arm m → ℕ
  | 0,v=>capLabel v
  | _+1,.inl v=>if v=0 then 3 else 0
  | m+1,.inr v=>armLabel m v

theorem port_label (m : ℕ) : armLabel m (port m)=3 := by cases m <;> rfl

theorem arm_label_three (m : ℕ) (x : Arm m) : armLabel m x=0 ∨ armLabel m x=3 := by
  induction m with
  | zero => exact (by decide +kernel : ∀ v : Fin 7,capLabel v=0 ∨ capLabel v=3) x
  | succ m ih =>
    rcases x with x|x
    · change (if x=0 then 3 else (0:ℕ))=0 ∨ (if x=0 then 3 else (0:ℕ))=3
      by_cases h : x=0 <;> simp [h]
    · exact ih x

theorem arm_label_valid (m : ℕ) (x : Arm m) (zero : armLabel m x=0) :
    ∃ y,(arm m).Adj y x ∧ armLabel m y=3 := by
  induction m with
  | zero => exact (by decide +kernel : ∀ v : Fin 7,capLabel v=0 →
                    ∃ w,cap.Adj w v ∧ capLabel w=3) x zero
  | succ m ih =>
    rcases x with x|x
    · by_cases e : x=3
      · subst x
        exact ⟨.inr (port m),⟨rfl,rfl⟩,port_label m⟩
      · change (if x=0 then 3 else (0:ℕ))=0 at zero
        have h (v : Fin 4) : v≠3 → (if v=0 then 3 else (0:ℕ))=0 → diamond.Adj 0 v := by
          intro _ _
          fin_cases v <;> simp_all <;> decide +kernel
        exact ⟨.inl 0,h x e zero,rfl⟩
    · obtain ⟨y,edge,w⟩ := ih x zero
      exact ⟨.inr y,edge,w⟩

def chainLabel (m : ℕ) : Whole m → ℕ
  | .inl v=>capLabel v
  | .inr v=>armLabel m v

theorem arm_weight (m : ℕ) : (∑ x : Arm m,armLabel m x)=3*m+6 := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    apply (Fintype.sum_sum_type (fun x : Fin 4⊕Arm m=>armLabel (m+1) x)).trans
    change (∑ x : Fin 4,if x=0 then 3 else (0:ℕ))+(∑ x : Arm m,armLabel m x)=_
    rw [ih,show (∑ x : Fin 4,if x=0 then 3 else (0:ℕ))=3 by decide +kernel]
    omega

theorem double_roman_upper (m : ℕ) : RomanDiameter.doubleRomanNumber (chain m)≤3*m+12 := by
  apply Nat.sInf_le
  refine ⟨chainLabel m,?_,?_,?_,?_⟩
  · apply (Fintype.sum_sum_type (fun x : Fin 7⊕Arm m=>chainLabel m x)).trans
    change (∑ x : Fin 7,capLabel x)+(∑ x : Arm m,armLabel m x)=_
    rw [arm_weight,show (∑ x : Fin 7,capLabel x)=6 by decide +kernel]
    omega
  · rintro (x|x)
    · exact (by decide +kernel : ∀ v : Fin 7,capLabel v≤3) x
    · change armLabel m x≤3
      rcases arm_label_three m x with h|h <;> omega
  · rintro (x|x) z
    · obtain ⟨y,e,h⟩ := (by decide +kernel : ∀ a : Fin 7,capLabel a=0 →
              ∃ b,cap.Adj b a ∧ capLabel b=3) x z
      exact Or.inl ⟨.inl y,e,h⟩
    · obtain ⟨y,e,h⟩ := arm_label_valid m x z
      exact Or.inl ⟨.inr y,e,h⟩
  · rintro (x|x) one
    · exact ((by decide +kernel : ∀ v : Fin 7,capLabel v≠1) x one).elim
    · change armLabel m x=1 at one
      rcases arm_label_three m x with h|h <;> omega

theorem normalized1784_unbounded (k : ℕ) :
    ∃ m, 3*RomanDiameter.doubleRomanNumber (chain m)+k<2*triameter (chain m) := by
  refine ⟨k+3,?_⟩
  have a := tri_lower (k+3)
  have b := double_roman_upper (k+3)
  omega

theorem no_double_roman_affine_slope_below_two (a b k : ℕ) (slope : a<2*b) :
    ∃ m,a*RomanDiameter.doubleRomanNumber (chain m)+k<b*triameter (chain m) := by
  let m := 12*a+k+1
  refine ⟨m,?_⟩
  have up := Nat.mul_le_mul_left a (double_roman_upper m)
  have low := Nat.mul_le_mul_left b (tri_lower m)
  have diff := Nat.mul_le_mul_right m (show 3*a+1≤6*b by omega)
  have mEq : m=12*a+k+1 := rfl
  nlinarith

#print axioms normalized1784_unbounded
#print axioms no_double_roman_affine_slope_below_two
end ClawFreeChain
