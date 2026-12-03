import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting four-slot windows, with a two-slot cap outside the central interval. -/
namespace OuterDiameter
open Finset
set_option maxHeartbeats 7000000
set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

def Near (level : V→ℕ) (j : ℕ) (v : V) : Prop :=
  level v≤j+1 ∧ j≤level v+2

def Extreme (level : V→ℕ) (a b : ℕ) (v : V) : Prop :=
  level v<a ∨ b<level v

def Far (level : V→ℕ) (a b : ℕ) (v : V) : Prop :=
  level v+1<a ∨ b+1<level v

instance (l : V→ℕ) (a b : ℕ) : DecidablePred (Far l a b) :=
  fun v=>inferInstanceAs (Decidable (l v+1<a∨b+1<l v))

theorem far_extreme {level : V→ℕ} {a b : ℕ} {v : V} (f : Far level a b v) :
    Extreme level a b v := by
  rcases f with f|f
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

instance (l : V→ℕ) (j : ℕ) : DecidablePred (Near l j) :=
  fun v=>inferInstanceAs (Decidable (l v≤j+1∧j≤l v+2))
instance (l : V→ℕ) (a b : ℕ) : DecidablePred (Extreme l a b) :=
  fun v=>inferInstanceAs (Decidable (l v<a∨b<l v))

private theorem pair_count (level : V→ℕ) (S : Finset V) (J : Finset ℕ) :
    (∑ j∈J,(S.filter (Near level j)).card)=
      ∑ s∈S,(J.filter (fun j=>Near level j s)).card := by
  calc
    _ = ∑ j∈J,∑ s∈S,(if Near level j s then (1:ℕ) else 0) := by simp
    _ = ∑ s∈S,∑ j∈J,(if Near level j s then (1:ℕ) else 0) := sum_comm
    _ = _ := by simp

private theorem one_cap (level : V→ℕ) (a b : ℕ) (v : V) :
    ((Icc a (b+1)).filter (fun j=>Near level j v)).card≤4 := by
  have sub : ((Icc a (b+1)).filter (fun j=>Near level j v))⊆Icc (level v-1) (level v+2) := by
    intro j h
    obtain ⟨_,w⟩ := mem_filter.mp h
    rcases w with ⟨q,p⟩
    exact mem_Icc.mpr ⟨by omega,p⟩
  have h := card_le_card sub
  rw [Nat.card_Icc] at h
  omega

private theorem extreme_cap (level : V→ℕ) (a b : ℕ) (v : V) (x : Extreme level a b v) :
    ((Icc a (b+1)).filter (fun j=>Near level j v)).card≤2 := by
  rcases x with left|right
  · have sub : ((Icc a (b+1)).filter (fun j=>Near level j v))⊆Icc a (a+1) := by
      intro j inJ
      obtain ⟨m,⟨lo,hi⟩⟩ := mem_filter.mp inJ
      exact mem_Icc.mpr ⟨(mem_Icc.mp m).1,by omega⟩
    have h := card_le_card sub
    rw [Nat.card_Icc] at h
    omega
  · have sub : ((Icc a (b+1)).filter (fun j=>Near level j v))⊆Icc b (b+1) := by
      intro j inJ
      obtain ⟨m,⟨lo,hi⟩⟩ := mem_filter.mp inJ
      exact mem_Icc.mpr ⟨by omega,(mem_Icc.mp m).2⟩
    have h := card_le_card sub
    rw [Nat.card_Icc] at h
    omega

private theorem far_cap (level : V→ℕ) (a b : ℕ) (v : V) (x : Far level a b v) :
    ((Icc a (b+1)).filter (fun j=>Near level j v)).card≤1 := by
  rcases x with left|right
  · have sub : ((Icc a (b+1)).filter (fun j=>Near level j v))⊆{a} := by
      intro j inJ
      obtain ⟨m,⟨lo,hi⟩⟩ := mem_filter.mp inJ
      have q := (mem_Icc.mp m).1
      exact mem_singleton.mpr (by omega)
    exact (card_le_card sub).trans (card_singleton _).le
  · have sub : ((Icc a (b+1)).filter (fun j=>Near level j v))⊆{b+1} := by
      intro j inJ
      obtain ⟨m,⟨lo,hi⟩⟩ := mem_filter.mp inJ
      have q := (mem_Icc.mp m).2
      exact mem_singleton.mpr (by omega)
    exact (card_le_card sub).trans (card_singleton _).le

private theorem sum_twos (S : Finset V) (p : V→Prop) [DecidablePred p] :
    (∑ v∈S, (if p v then (2:ℕ) else 0))=2*(S.filter p).card := by
  calc
    _ = ∑ v∈S,2*(if p v then (1:ℕ) else 0) := by
      apply sum_congr rfl
      intro v _
      by_cases h : p v <;> simp [h]
    _ = 2*(∑ v∈S,(if p v then (1:ℕ) else 0)) := (mul_sum ..).symm
    _ = _ := by simp

theorem window_slack (level : V→ℕ) (S : Finset V) {a b L : ℕ} (ab : a≤b) (bL : b≤L)
    (outside : a+(L-b)≤(S.filter (Extreme level a b)).card)
    (first : 0<(S.filter (Near level a)).card)
    (last : 0<(S.filter (Near level (b+1))).card)
    (internal : ∀ j,a<j→j≤b→2≤(S.filter (Near level j)).card) :
    2*L+2+(S.filter (Far level a b)).card≤4*S.card := by
  let J := Icc a (b+1)
  let M := Ico (a+1) (b+1)
  have inc : M⊆J := by intro j hj; change j∈Icc a (b+1); have f := mem_Ico.mp hj; exact mem_Icc.mpr ⟨by omega,by omega⟩
  have inter : J.filter (·∈M)=M := by ext j; simp only [mem_filter]; exact ⟨And.right,fun h=>⟨inc h,h⟩⟩
  have demands : ∀ j∈J,1+(if j∈M then 1 else 0)≤(S.filter (Near level j)).card := by
    intro j hj
    have ⟨lo,hi⟩ := mem_Icc.mp hj
    by_cases mid : j∈M
    · have ⟨l,h⟩ := mem_Ico.mp mid
      simpa only [if_pos mid] using internal j (by omega) (by omega)
    · have h : j=a∨j=b+1 := by
        change j∉Ico (a+1) (b+1) at mid
        rw [mem_Ico] at mid
        omega
      rcases h with rfl|rfl
      · simpa only [if_neg mid,Nat.add_zero] using Nat.succ_le_of_lt first
      · simpa only [if_neg mid,Nat.add_zero] using Nat.succ_le_of_lt last
  have low := sum_le_sum demands
  rw [sum_add_distrib,sum_boole,inter] at low
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at low
  have highs : ∀ v∈S,((J.filter (fun j=>Near level j v)).card+
      (if Extreme level a b v then 2 else 0)+(if Far level a b v then 1 else 0))≤4 := by
    intro v _
    by_cases far : Far level a b v
    · have e := far_extreme far
      rw [if_pos e,if_pos far]
      have c : (J.filter (fun j=>Near level j v)).card≤1 := far_cap level a b v far
      exact Nat.add_le_add_right (Nat.add_le_add_right c 2) 1
    · rw [if_neg far,Nat.add_zero]
      by_cases h : Extreme level a b v
      · rw [if_pos h]
        have c := extreme_cap level a b v h
        exact Nat.add_le_add_right c 2
      · rw [if_neg h,Nat.add_zero]
        exact one_cap level a b v
  have upper := sum_le_sum highs
  rw [sum_add_distrib,sum_add_distrib,sum_twos,sum_boole] at upper
  simp only [sum_const,Nat.nsmul_eq_mul] at upper
  rw [pair_count] at low
  have JC : J.card=b+2-a := Nat.card_Icc a (b+1)
  have MC : M.card=b-a := by dsimp [M]; rw [Nat.card_Ico]; omega
  let U := ∑ s∈S,(J.filter (fun j=>Near level j s)).card
  have loNum : 2*(b-a)+2≤U := by
    calc
      2*(b-a)+2 = J.card+M.card := by rw [JC,MC]; omega
      _ ≤ U := low
  have upNum : U+2*(S.filter (Extreme level a b)).card+(S.filter (Far level a b)).card≤4*S.card := by
    simpa only [U,Nat.cast_id,Nat.mul_comm] using upper
  have h : 2*L+2≤U+2*(S.filter (Extreme level a b)).card := by
    calc
      2*L+2 = (2*(b-a)+2)+2*(a+(L-b)) := by omega
      _ ≤ U+2*(S.filter (Extreme level a b)).card := Nat.add_le_add loNum (Nat.mul_le_mul_left _ outside)
  exact (Nat.add_le_add_right h _).trans upNum

theorem window_bound (level : V→ℕ) (S : Finset V) {a b L : ℕ} (ab : a≤b) (bL : b≤L)
    (outside : a+(L-b)≤(S.filter (Extreme level a b)).card)
    (first : 0<(S.filter (Near level a)).card)
    (last : 0<(S.filter (Near level (b+1))).card)
    (internal : ∀ j,a<j→j≤b→2≤(S.filter (Near level j)).card) : L+1≤2*S.card := by
  have h := window_slack level S ab bL outside first last internal
  omega

#print axioms window_bound
end OuterDiameter
