import CardinalityElevenThreeFiveCreditCheck

namespace UnionClosedBoundary.FiniteMask
open Finset

def triFixedResidual (S : List ℕ) (W : List TriRow) (k : ℕ)
    (fixed : List (ℕ×Bool)) (x : ℕ) : ℤ :=
  if x∈S ∨ (x,true)∈fixed then triResidual S W k x
  else if (x,false)∈fixed then 0 else max 0 (triResidual S W k x)

def triFixedCost (S xs : List ℕ) (W : List TriRow) (k : ℕ)
    (fixed : List (ℕ×Bool)) : ℤ :=
  (∑ r∈W.toFinset, (r.weight:ℤ))+
    ∑ x∈xs.toFinset, triFixedResidual S W k fixed x

def triFixedCreditCheck (S xs : List ℕ) (W : List TriRow) (k : ℕ)
    (fixed : List (ℕ×Bool)) : Prop :=
  0<k ∧ (∀ x∈xs,x<2048) ∧
  (∀ x∈List.range 2048, triInside S x → x∈xs) ∧
  (∀ r∈W, r.valid S xs) ∧ triFixedCost S xs W k fixed≤376*k

instance (S xs : List ℕ) (W : List TriRow) (k : ℕ) (fixed : List (ℕ×Bool)) :
    Decidable (triFixedCreditCheck S xs W k fixed) := by
  unfold triFixedCreditCheck
  infer_instance

theorem triFixedCreditCheck_sound
    (S xs : List ℕ) (W : List TriRow) (k : ℕ) (fixed : List (ℕ×Bool)) (ok : triFixedCreditCheck S xs W k fixed)
    (v : ℕ → ℤ) (binary : ∀ a, v a=0∨v a=1) (known : ∀ a∈S, v a=1)
    (values : ∀ a b, (a,b)∈fixed → v a=if b then 1 else 0)
    (forbid : ∀ a, (decode 11 a).card=5 → a∉S → v a=0)
    (closed : ∀ a b, v a+v b-v (a|||b)≤1) :
    (∑ x∈xs.toFinset, triCredit S x*v x)≤376 := by
  classical
  obtain ⟨hk,_,_,checked,cost⟩ := ok
  let I := xs.toFinset
  let R := W.toFinset
  let expr (r : TriRow) := v r.a+v r.b-(if r.up then v r.join else 0)
  have row_le (r : TriRow) (hr : r∈R) : expr r≤1 := by
    obtain ⟨_,_,ok⟩ := checked r (List.mem_toFinset.mp hr)
    by_cases up : r.up=true
    · simpa [expr,TriRow.join,up] using closed r.a r.b
    · simp only [up] at ok
      have zero := forbid r.join ok.1 ok.2
      have le := closed r.a r.b
      change v r.a+v r.b-v r.join≤1 at le
      simpa [expr,up,zero] using le
  have row_sum (r : TriRow) (hr : r∈R) :
      (∑ x∈I, r.coeff x*v x)=expr r := by
    obtain ⟨a,b,chk⟩ := checked r (List.mem_toFinset.mp hr)
    have ha : r.a∈I := List.mem_toFinset.mpr a
    have hb : r.b∈I := List.mem_toFinset.mpr b
    by_cases up : r.up=true
    · have hJ : r.join∈I := List.mem_toFinset.mpr (by simpa [up] using chk)
      simp only [TriRow.coeff,up,Bool.true_and,beq_iff_eq,expr,if_true,
        sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ite_mul,one_mul,zero_mul,
        sum_ite_eq',ha,hb,hJ]
    · simp only [TriRow.coeff,expr,up,Bool.false_and,
        Bool.false_eq_true,if_false,sub_zero,add_mul,sum_add_distrib,ite_mul,
        one_mul,zero_mul,sum_ite_eq',ha,hb,if_true]
  have rem (x : ℕ) :
      triResidual S W k x*v x≤triFixedResidual S W k fixed x := by
    by_cases yes : x∈S ∨ (x,true)∈fixed
    · have h : v x=1 := yes.elim (known x) (fun w => values x true w)
      simp [triFixedResidual,yes,h]
    · by_cases no : (x,false)∈fixed
      · have h : v x=0 := values x false no
        simp [triFixedResidual,yes,no,h]
      · simp only [triFixedResidual,if_neg yes,if_neg no]
        rcases binary x with h|h
        · rw [h,mul_zero]
          exact le_max_left _ _
        · rw [h,mul_one]
          exact le_max_right _ _
  have e : (k:ℤ)*(∑ x∈I, triCredit S x*v x) =
      (∑ r∈R, (r.weight:ℤ)*expr r)+(∑ x∈I, triResidual S W k x*v x) := by
    rw [mul_sum]
    calc
      _ = ∑ x∈I, ((∑ r∈R, (r.weight:ℤ)*r.coeff x)+triResidual S W k x)*v x := by
        apply sum_congr rfl
        intro x _
        unfold triResidual
        change _ = ((∑ r∈R, (r.weight:ℤ)*r.coeff x)+
          ((k:ℤ)*triCredit S x-∑ r∈R, (r.weight:ℤ)*r.coeff x))*v x
        ring
      _ = (∑ x∈I, (∑ r∈R, (r.weight:ℤ)*r.coeff x)*v x)+
          (∑ x∈I, triResidual S W k x*v x) := by simp_rw [add_mul,sum_add_distrib]
      _ = _ := by
        congr 1
        simp_rw [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro r rr
        simp_rw [mul_assoc]
        rw [←mul_sum,row_sum r rr]
  have h1 : (∑ r∈R, (r.weight:ℤ)*expr r)≤∑ r∈R, (r.weight:ℤ) := by
    apply sum_le_sum
    intro r hr
    simpa using mul_le_mul_of_nonneg_left (row_le r hr) (Int.natCast_nonneg r.weight)
  have h2 := sum_le_sum (s:=I) (fun x _ => rem x)
  have fin : (k:ℤ)*(∑ x∈I, triCredit S x*v x)≤(k:ℤ)*376 := by
    rw [e]
    have z := add_le_add h1 h2
    change triFixedCost S xs W k fixed≤(376:ℤ)*k at cost
    exact z.trans (cost.trans_eq (mul_comm _ _))
  exact le_of_mul_le_mul_left fin (by exact_mod_cast hk)


inductive TriFixedProof (S : List ℕ) : List (ℕ×Bool) → Type
  | leaf {F} (xs : List ℕ) (W : List TriRow) (k : ℕ)
      (checked : triFixedCreditCheck S xs W k F) : TriFixedProof S F
  | split {F} (x : ℕ) (no : TriFixedProof S ((x,false)::F))
      (yes : TriFixedProof S ((x,true)::F)) : TriFixedProof S F

theorem TriFixedProof.sound {S : List ℕ} {F : List (ℕ×Bool)} (P : TriFixedProof S F)
    (v : ℕ → ℤ) (binary : ∀ a, v a=0∨v a=1) (known : ∀ a∈S,v a=1)
    (forbid : ∀ a,(decode 11 a).card=5 → a∉S → v a=0)
    (closed : ∀ a b,v a+v b-v (a|||b)≤1) (values : ∀ a b,(a,b)∈F → v a=if b then 1 else 0) :
    ∃ xs : List ℕ, (∀ x∈List.range 2048, triInside S x → x∈xs) ∧
      (∑ x∈xs.toFinset, triCredit S x*v x)≤376 := by
  induction P with
  | leaf xs W k checked =>
    exact ⟨xs,checked.2.2.1,triFixedCreditCheck_sound S xs W k _ checked v binary known values forbid closed⟩
  | @split F x _ _ p0 p1 =>
    have ext (b : Bool) (e : v x=if b then 1 else 0) :
        ∀ a c,(a,c)∈(x,b)::F → v a=if c then 1 else 0 := by
      intro a c h
      rcases List.mem_cons.mp h with h|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact e
      · exact values _ _ h
    rcases binary x with b|b
    · exact p0 (ext false b)
    · exact p1 (ext true b)

#print axioms TriFixedProof.sound
end UnionClosedBoundary.FiniteMask
