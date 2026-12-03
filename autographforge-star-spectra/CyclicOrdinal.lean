import Mathlib.Tactic

namespace LapComplement
set_option linter.unusedSimpArgs false

/-- Edges consecutive in the linear order or across the two ends. -/
def cyclicAdj {n : ℕ} (i j : Fin n) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
    (i.val=0 ∧ j.val+1=n) ∨ (j.val=0 ∧ i.val+1=n)

def prevIndex {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val=0 then ⟨n-1,by omega⟩ else ⟨i.val-1,by omega⟩

def nextIndex {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val+1=n then ⟨0,by omega⟩ else ⟨i.val+1,by omega⟩

theorem prev_next_ne {n : ℕ} (size : 3≤n) (i : Fin n) :
    prevIndex i≠nextIndex i := by
  intro h
  have eq := congrArg Fin.val h
  have il := i.isLt
  by_cases z : i.val=0
  · have q : i.val+1≠n := by omega
    have pe : (prevIndex i).val=n-1 := by simp only [prevIndex,dif_pos z]
    have qe : (nextIndex i).val=i.val+1 := by simp only [nextIndex,dif_neg q]
    rw [pe,qe] at eq
    omega
  · have pe : (prevIndex i).val=i.val-1 := by simp only [prevIndex,dif_neg z]
    by_cases q : i.val+1=n
    · have qe : (nextIndex i).val=0 := by simp only [nextIndex,dif_pos q]
      rw [pe,qe] at eq
      omega
    · have qe : (nextIndex i).val=i.val+1 := by simp only [nextIndex,dif_neg q]
      rw [pe,qe] at eq
      omega

theorem prev_cyclicAdj {n : ℕ} (i : Fin n) : cyclicAdj i (prevIndex i) := by
  have il := i.isLt
  by_cases z : i.val=0
  · have eq : (prevIndex i).val=n-1 := by simp only [prevIndex,dif_pos z]
    exact Or.inr (Or.inr (Or.inl ⟨z,by omega⟩))
  · have eq : (prevIndex i).val=i.val-1 := by simp only [prevIndex,dif_neg z]
    exact Or.inr (Or.inl (by omega))

theorem next_cyclicAdj {n : ℕ} (i : Fin n) : cyclicAdj i (nextIndex i) := by
  unfold cyclicAdj nextIndex
  split
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,by assumption⟩))
  · exact Or.inl rfl

#print axioms prev_next_ne
end LapComplement
