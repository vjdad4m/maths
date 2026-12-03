import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic

open Multiset

namespace PathResidueArithmetic
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- Havel–Hakimi reduction, including a failure branch for invalid data. -/
def hh (s : Multiset ℕ) : Option ℕ :=
  match eq : s.sort (·≥·) with
  | [] => some 0
  | 0::_ => some s.card
  | (d+1)::r =>
    if d+1≤r.length ∧ 0∉r.take (d+1) then
      hh (((r.take (d+1)).map (fun x=>x-1) ++ r.drop (d+1)) : List ℕ)
    else none
termination_by s.card
decreasing_by
  have z := congrArg List.length eq
  simp only [length_sort,List.length_cons] at z
  simp only [coe_card,List.length_append,List.length_map,List.length_take,List.length_drop]
  omega

def bag (t o z : ℕ) : Multiset ℕ := replicate t 2+replicate o 1+replicate z 0

private theorem sort_zeros (z : ℕ) : (replicate z (0:ℕ)).sort (·≥·)=List.replicate z 0 := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [replicate_succ,sort_cons,ih,List.replicate_succ]
    intro x hx
    simpa using (mem_replicate.mp hx).2.le

private theorem sort_ones (o z : ℕ) :
    (replicate o (1:ℕ)+replicate z 0).sort (·≥·)=List.replicate o 1++List.replicate z 0 := by
  induction o with
  | zero => simp [sort_zeros]
  | succ o ih =>
    rw [replicate_succ,cons_add,sort_cons,ih,List.replicate_succ,List.cons_append]
    intro x hx
    rw [mem_add] at hx
    rcases hx with h|h
    · exact (mem_replicate.mp h).2.le
    · have e := (mem_replicate.mp h).2
      omega

theorem sort_bag (t o z : ℕ) :
    (bag t o z).sort (·≥·)=List.replicate t 2++List.replicate o 1++List.replicate z 0 := by
  induction t with
  | zero => simpa [bag] using sort_ones o z
  | succ t ih =>
    unfold bag at ih ⊢
    rw [replicate_succ,cons_add,cons_add,sort_cons,ih,List.replicate_succ,List.cons_append,List.cons_append]
    intro x hx
    rw [mem_add,mem_add] at hx
    rcases hx with (h|h)|h
    · exact (mem_replicate.mp h).2.le
    · have e := (mem_replicate.mp h).2
      omega
    · have e := (mem_replicate.mp h).2
      omega

private theorem hh_zero (z : ℕ) : hh (bag 0 0 z)=some z := by
  cases z <;> rw [hh,sort_bag] <;> simp [bag,List.replicate_succ]

private theorem hh_three (t o z : ℕ) : hh (bag (t+3) o z)=hh (bag t (o+2) z) := by
  have c : ((1::1::(List.replicate t 2++(List.replicate o 1++List.replicate z 0)) : List ℕ) : Multiset ℕ)=
      bag t (o+2) z := by
    change ({1}+({1}+(replicate t 2+(replicate o 1+replicate z 0))))=_
    simp only [bag,replicate_succ,←singleton_add]
    ac_rfl
  conv_lhs => rw [hh,sort_bag]
  simp [List.replicate_succ,List.append_assoc,c]

private theorem hh_ones (o z : ℕ) :
    hh (bag 0 (o+2) z)=hh (bag 0 o (z+1)) := by
  have c : ((0::(List.replicate o 1++List.replicate z 0) : List ℕ) : Multiset ℕ)=
      bag 0 o (z+1) := by
    change ({0}+(replicate o 1+replicate z 0))=_
    simp only [bag,replicate_zero,zero_add,replicate_succ,←singleton_add]
    ac_rfl
  conv_lhs => rw [hh,sort_bag]
  simp [List.replicate_succ,List.append_assoc,c]

private theorem hh_rem1 (o z : ℕ) :
    hh (bag 1 (o+2) z)=hh (bag 0 o (z+2)) := by
  have c : ((0::0::(List.replicate o 1++List.replicate z 0) : List ℕ) : Multiset ℕ)=
      bag 0 o (z+2) := by
    change ({0}+({0}+(replicate o 1+replicate z 0)))=_
    simp only [bag,replicate_zero,zero_add,replicate_succ,←singleton_add]
    ac_rfl
  conv_lhs => rw [hh,sort_bag]
  simp [List.replicate_succ,List.append_assoc,c]

private theorem hh_rem2 (o z : ℕ) :
    hh (bag 2 (o+2) z)=hh (bag 0 (o+2) (z+1)) := by
  have c : ((1::0::1::(List.replicate o 1++List.replicate z 0) : List ℕ) : Multiset ℕ)=
      bag 0 (o+2) (z+1) := by
    change ({1}+({0}+({1}+(replicate o 1+replicate z 0))))=_
    simp only [bag,replicate_zero,zero_add,replicate_succ,←singleton_add]
    ac_rfl
  conv_lhs => rw [hh,sort_bag]
  simp [List.replicate_succ,List.append_assoc,c]

private theorem hh_even (o z : ℕ) : hh (bag 0 (2*o) z)=some (z+o) := by
  induction o generalizing z with
  | zero => simpa using hh_zero z
  | succ o ih =>
    have e : 2*(o+1)=2*o+2 := by omega
    rw [e,hh_ones,ih]
    congr 1
    omega

theorem hh_path_counts (t o z : ℕ) :
    hh (bag t (2*o+2) z)=some (z+o+(t+2)/3+1) := by
  induction t using Nat.strong_induction_on generalizing o z with
  | h t ih =>
    by_cases big : 3≤t
    · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le big
      have q : t=j+3 := by omega
      rw [q,hh_three]
      have h1 : 2*o+2+2=2*(o+1)+2 := by omega
      rw [h1,ih j (by omega)]
      congr 1
      omega
    · have q : t=0 ∨ t=1 ∨ t=2 := by omega
      rcases q with e|e|e
      · subst t
        have h1 : 2*o+2=2*(o+1) := by omega
        rw [h1,hh_even]
        congr 1
      · subst t
        rw [hh_rem1,hh_even]
        congr 1
        omega
      · subst t
        rw [hh_rem2]
        have h1 : 2*o+2=2*(o+1) := by omega
        rw [h1,hh_even]
        congr 1
        omega

#print axioms hh_path_counts
end PathResidueArithmetic
