import CardinalityRankDensity

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Normalized mean of a monotone function on Boolean ranks. The
proof compares its value at both ends of every regular bipartite
incidence edge. -/
theorem powerset_layer_weight_density_le
    (T : Finset V) (f : Finset V→ℕ) (s t : ℕ) (st : s≤t)
    (increasing : ∀ A∈T.powersetCard s,∀ B∈T.powersetCard t,A⊆B→f A≤f B) :
    (∑ A∈T.powersetCard s,f A)*(T.powersetCard t).card ≤
    (∑ B∈T.powersetCard t,f B)*(T.powersetCard s).card := by
  classical
  let L := T.powersetCard s
  let U := T.powersetCard t
  let c := (T.card-s).choose (t-s)
  let d := t.choose s
  have up (A : Finset V) (a : A∈L) : (U.filter (A⊆·)).card=c := by
    obtain ⟨tA,as⟩ := mem_powersetCard.mp a
    exact (card_filter_powersetCard_subset A T t tA (as ▸ st)).trans (by rw [as])
  have down (B : Finset V) (b : B∈U) : (L.filter (·⊆B)).card=d := by
    obtain ⟨bT,bt⟩ := mem_powersetCard.mp b
    have e : L.filter (·⊆B)=B.powersetCard s := by
      ext A
      simp only [L,mem_filter,mem_powersetCard]
      exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨b,a⟩,fun ⟨ab,a⟩ => ⟨⟨ab.trans bT,a⟩,ab⟩⟩
    rw [e,card_powersetCard,bt]
  have left (g : Finset V→ℕ) :
      (∑ A∈L,∑ B∈U,if A⊆B then g A else 0)=(∑ A∈L,g A)*c := by
    rw [sum_mul]
    apply sum_congr rfl
    intro A a
    rw [←sum_filter,sum_const,nsmul_eq_mul,up A a,Nat.mul_comm,Nat.cast_id]
  have right (g : Finset V→ℕ) :
      (∑ A∈L,∑ B∈U,if A⊆B then g B else 0)=(∑ B∈U,g B)*d := by
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro B b
    rw [←sum_filter,sum_const,nsmul_eq_mul,down B b,Nat.mul_comm,Nat.cast_id]
  have balance : L.card*c=U.card*d := by
    have h := (left (fun _ => 1)).symm.trans (right (fun _ => 1))
    simpa using h
  have part : (∑ A∈L,f A)*c≤(∑ B∈U,f B)*d := by
    rw [←left,←right]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    by_cases ab : a⊆b
    · simp only [if_pos ab]
      exact increasing a ha b hb ab
    · simp [ab]
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos st : 0<d)
  calc
    ((∑ A∈L,f A)*U.card)*d = ((∑ A∈L,f A)*c)*L.card := by
      rw [Nat.mul_assoc,←balance]
      ac_rfl
    _ ≤ ((∑ B∈U,f B)*d)*L.card := Nat.mul_le_mul_right _ part
    _ = _ := by
      change _ = ((∑ B∈U,f B)*L.card)*d
      ac_rfl

/-- A reference rank score may have surplus rather than exact
balance. If every observed positive rank is at least as dense
as every observed negative rank, the score remains nonnegative. -/
theorem score_nonnegative_of_cross_rank_density
    (R : Finset ℕ) (c d w : ℕ→ℤ)
    (cref : ∀ a∈R,0≤c a) (dobs : ∀ a∈R,0≤d a)
    (zero : ∀ a∈R,c a=0→d a=0)
    (base : 0≤∑ a∈R,w a*c a)
    (cross : ∀ a∈R,∀ b∈R,w a<0→0≤w b→d a*c b≤d b*c a) :
    0≤∑ a∈R,w a*d a := by
  classical
  let L := R.filter (fun a => w a<0)
  let U := R.filter (fun a => ¬w a<0)
  let X := ∑ a∈L,(-w a)*d a
  let Y := ∑ b∈U,w b*d b
  let A := ∑ a∈L,(-w a)*c a
  let B := ∑ b∈U,w b*c b
  have split (f : ℕ→ℤ) :
      (∑ a∈R,w a*f a)=(∑ b∈U,w b*f b) - (∑ a∈L,(-w a)*f a) := by
    rw [←sum_filter_add_sum_filter_not R (fun a => w a<0) (fun a => w a*f a)]
    change (∑ a∈L,w a*f a)+(∑ b∈U,w b*f b)=_
    simp only [neg_mul,sum_neg_distrib,sub_neg_eq_add]
    exact add_comm _ _
  have ref : A≤B := sub_nonneg.mp (by rw [split] at base; exact base)
  have a0 : 0≤A := sum_nonneg (fun a ha =>
    mul_nonneg (neg_nonneg.mpr (mem_filter.mp ha).2.le) (cref a (mem_filter.mp ha).1))
  have y0 : 0≤Y := sum_nonneg (fun b hb =>
    mul_nonneg (le_of_not_gt (mem_filter.mp hb).2) (dobs b (mem_filter.mp hb).1))
  have b0 : 0≤B := a0.trans ref
  have product : X*B≤Y*A := by
    unfold X B Y A
    simp only [mul_sum,sum_mul]
    rw [sum_comm (s:=U) (t:=L)]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    obtain ⟨ar,an⟩ := mem_filter.mp ha
    obtain ⟨br,bn⟩ := mem_filter.mp hb
    have e := Int.mul_le_mul_of_nonneg_left (cross a ar b br an (le_of_not_gt bn))
      (mul_nonneg (neg_nonneg.mpr an.le) (le_of_not_gt bn))
    calc
      _ = (-w a*w b)*(d a*c b) := by ring
      _ ≤ (-w a*w b)*(d b*c a) := e
      _ = _ := by ring
  rw [split]
  change 0≤Y-X
  apply sub_nonneg.mpr
  rcases eq_or_lt_of_le b0 with eb|pb
  · have ea : A=0 := by omega
    have van : ∀ a∈L,(-w a)*c a=0 :=
      (sum_eq_zero_iff_of_nonneg (fun a ha =>
        mul_nonneg (neg_nonneg.mpr (mem_filter.mp ha).2.le) (cref a (mem_filter.mp ha).1))).mp ea
    have x0 : X=0 := by
      apply sum_eq_zero
      intro a ha
      have wa : -w a≠0 := by
        have v := (mem_filter.mp ha).2
        omega
      have ca : c a=0 := (mul_eq_zero.mp (van a ha)).resolve_left wa
      rw [zero a (mem_filter.mp ha).1 ca,mul_zero]
    exact x0.symm ▸ y0
  · exact Int.le_of_mul_le_mul_right
      (product.trans (Int.mul_le_mul_of_nonneg_left ref y0)) pb

#print axioms powerset_layer_weight_density_le
#print axioms score_nonnegative_of_cross_rank_density
end UnionClosedBoundary
