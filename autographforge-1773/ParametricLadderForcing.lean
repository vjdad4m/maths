import ParametricLadderGraph

namespace TwinCappedLadder
open SimpleGraph Finset
set_option maxHeartbeats 14000000

def Stable {n : ℕ} (X : Set (V n)) : Prop :=
  ∀ u∈X,∀ v,(G n).Adj u v → (∀ w,(G n).Adj u w → w≠v → w∈X) → v∈X
def Forces {n : ℕ} (S : Finset (V n)) : Prop :=
  ∀ X : Set (V n),(S : Set (V n))⊆X → Stable X → ∀ v,v∈X
def Total {n : ℕ} (S : Finset (V n)) : Prop :=
  Forces S ∧ ∀ u∈S,∃ v∈S,(G n).Adj u v
def closed {n : ℕ} (S : Finset (V n)) : Finset (V n) :=
  univ.filter (fun x=>x∈S ∨ ∃ u∈S,(G n).Adj u x)

noncomputable def zero (n : ℕ) : ℕ := sInf {k | ∃ S : Finset (V n),Forces S ∧ S.card=k}
noncomputable def total (n : ℕ) : ℕ := sInf {k | ∃ S : Finset (V n),Total S ∧ S.card=k}
noncomputable def power (n : ℕ) : ℕ := sInf {k | ∃ S : Finset (V n),Forces (closed S) ∧ S.card=k}
noncomputable def connZero (n : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset (V n),Forces S ∧ ((G n).induce (S : Set (V n))).Connected ∧ S.card=k}

private theorem mono {n : ℕ} {A B : Finset (V n)} (sub : A⊆B) (h : Forces A) : Forces B :=
  fun X inc st=>h X (fun _ v=>inc (sub v)) st

private theorem force_three {n : ℕ} {X : Set (V n)} (st : Stable X)
    {u v a b : V n} (um : u∈X) (am : a∈X) (bm : b∈X)
    (spec : ∀ w,(G n).Adj u w ↔ w=v ∨ w=a ∨ w=b) : v∈X := by
  apply st u um v ((spec v).mpr (Or.inl rfl))
  intro w e ne
  rcases (spec w).mp e with h|h|h
  · exact (ne h).elim
  · exact h.symm ▸ am
  · exact h.symm ▸ bm

private def seed (n : ℕ) : Finset (V n) :=
  {leftTwin n false,leftTwin n true,leftPort n false,rightTwin n false}
private def totalSeed (n : ℕ) : Finset (V n) := insert (rightTwin n true) (seed n)
private def powerSeed (n : ℕ) : Finset (V n) := {leftTwin n false,rightTwin n false}

theorem seed_forces (n : ℕ) (p : 0<n) : Forces (seed n) := by
  intro X inc st
  have lf : leftTwin n false∈X := inc (by simp [seed])
  have lt : leftTwin n true∈X := inc (by simp [seed])
  have pf : leftPort n false∈X := inc (by simp [seed])
  have rf : rightTwin n false∈X := inc (by simp [seed])
  have pt : leftPort n true∈X := by
    apply force_three st lf lt pf
    intro w
    rw [left_neighbors n false w]
    tauto
  have fill (i : ℕ) : ∀ hi : i ≤ n+2,∀ b : Bool,vertex n i (by omega) b∈X := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi b
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 3 ≤ i by omega) with rfl|rfl|rfl|h
      · cases b
        · exact lf
        · exact lt
      · cases b
        · exact pf
        · exact pt
      · have cb : leftPort n b∈X := by cases b; exact pf; exact pt
        apply force_three st cb lf lt
        intro w
        rw [near_neighbors n p b w]
        tauto
      · let j := i-1
        have jl : 2 ≤ j := by dsimp [j]; omega
        have jh : j≤n+1 := by dsimp [j]; omega
        have jlt : j < i := by dsimp [j]; omega
        have klt : j-1 < i := by omega
        have hu := ih j jlt (by omega) b
        have h1 := ih j jlt (by omega) (!b)
        have h2 := ih (j-1) klt (by omega) b
        have out := force_three st hu h1 h2 (v:=vertex n (j+1) (by omega) b) (by
          intro w
          rw [middle_neighbors n j jl jh b w]
          tauto)
        have calc' : j+1=i := by dsimp [j]; omega
        simpa only [calc'] using out
  have prf : rightPort n false∈X := fill (n+2) le_rfl false
  have prt : rightPort n true∈X := fill (n+2) le_rfl true
  have rt : rightTwin n true∈X := by
    apply force_three st rf prf prt
    exact right_neighbors n false
  rintro ⟨v,b⟩
  have vh := v.isLt
  by_cases bound : v.val≤n+2
  · exact fill v.val bound b
  · have h : v.val=n+3 := by omega
    have eq : (v,b)=rightTwin n b := Prod.ext (Fin.ext h) rfl
    rw [eq]
    cases b
    · exact rf
    · exact rt

theorem zero_upper (n : ℕ) (p : 0<n) : zero n≤4 := by
  have a := Nat.sInf_le (s:={k | ∃ S : Finset (V n),Forces S ∧ S.card=k})
    ⟨seed n,seed_forces n p,rfl⟩
  have b : (seed n).card≤4 := by
    unfold seed
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  exact a.trans b

theorem total_upper (n : ℕ) (p : 0<n) : total n≤5 := by
  have hs : Total (totalSeed n) := by
    refine ⟨mono (subset_insert _ _) (seed_forces n p),?_⟩
    intro u hu
    simp only [totalSeed,seed,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl
    · exact ⟨rightTwin n false,by simp [totalSeed,seed],(right_neighbors n true _).mpr (Or.inl rfl)⟩
    · exact ⟨leftTwin n true,by simp [totalSeed,seed],(left_neighbors n false _).mpr (Or.inl rfl)⟩
    · exact ⟨leftTwin n false,by simp [totalSeed,seed],(left_neighbors n true _).mpr (Or.inl rfl)⟩
    · exact ⟨leftTwin n false,by simp [totalSeed,seed],(near_neighbors n p false _).mpr (Or.inl rfl)⟩
    · exact ⟨rightTwin n true,by simp [totalSeed,seed],(right_neighbors n false _).mpr (Or.inl rfl)⟩
  have a := Nat.sInf_le (s:={k | ∃ S : Finset (V n),Total S ∧ S.card=k}) ⟨totalSeed n,hs,rfl⟩
  have b : (totalSeed n).card≤5 := by
    unfold totalSeed seed
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  exact a.trans b

theorem power_upper (n : ℕ) (p : 0<n) : power n≤2 := by
  have sub : seed n⊆closed (powerSeed n) := by
    intro v hv
    simp only [seed,mem_insert,mem_singleton] at hv
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases hv with rfl|rfl|rfl|rfl
    · exact Or.inl (by simp [powerSeed])
    · exact Or.inr ⟨leftTwin n false,by simp [powerSeed],(left_neighbors n false _).mpr (Or.inl rfl)⟩
    · exact Or.inr ⟨leftTwin n false,by simp [powerSeed],(left_neighbors n false _).mpr (Or.inr (Or.inl rfl))⟩
    · exact Or.inl (by simp [powerSeed])
  have h := Nat.sInf_le (s:={k | ∃ S : Finset (V n),Forces (closed S) ∧ S.card=k})
    ⟨powerSeed n,mono sub (seed_forces n p),rfl⟩
  refine h.trans ?_
  unfold powerSeed
  exact (card_insert_le _ _).trans (by simp)

#print axioms seed_forces
#print axioms power_upper
end TwinCappedLadder
