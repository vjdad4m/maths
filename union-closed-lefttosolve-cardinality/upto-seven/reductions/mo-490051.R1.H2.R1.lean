import OMAReductions.R_mo_490051_R1

/-! Separate the solved at-most-seven-element and pair-member cases from the residual. -/

namespace OMA.R_mo_490051_R1_H2_R1

def H1 : Prop :=
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 0 < n →
      (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      ¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B) →
      (n ≤ 7 ∨ ∃ A ∈ F, A.card = 2) →
      ∃ k : Fin n,
        (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
          ∑ A ∈ F.filter (fun A => k ∈ A), A.card

def H2 : Prop :=
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 0 < n →
      (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      ¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B) →
      ¬ (n ≤ 7 ∨ ∃ A ∈ F, A.card = 2) →
      ∃ k : Fin n,
        (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
          ∑ A ∈ F.filter (fun A => k ∈ A), A.card

theorem main : H1 → H2 → OMA.R_mo_490051_R1.H2 := by
  intro small rest n F hn hcover hu hnot
  by_cases h : (n ≤ 7 ∨ ∃ A ∈ F, A.card = 2)
  · exact small n F hn hcover hu hnot h
  · exact rest n F hn hcover hu hnot h

end OMA.R_mo_490051_R1_H2_R1

