import CardinalityFiniteOmissionLP

namespace UnionClosedBoundary.FiniteMask
open Finset

/-- If all pairwise joins of distinct masks in the clique are absent,
at most one mask in the clique is present. -/
theorem shapeLPModel_exclusionClique {n s H S} (M : ShapeLPModel n s H S)
    (C : Finset ℕ) (bound : ∀ a ∈ C, a < 2^n)
    (absent : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → M.v (a ||| b) = 0) :
    ∑ a ∈ C, M.v a ≤ 1 := by
  classical
  by_cases hz : ∀ a∈C, M.v a = 0
  · rw [sum_eq_zero hz]
    decide
  · push Not at hz
    obtain ⟨b,hb,hvb⟩ := hz
    have one : M.v b=1 := (M.binary b).resolve_left hvb
    calc
      ∑ a ∈ C, M.v a ≤ ∑ a ∈ C, (if a=b then (1:ℤ) else 0) := by
        apply sum_le_sum
        intro a ha
        by_cases e : a=b
        · simp [e,one]
        · rw [if_neg e]
          have h := M.closed a b (bound a ha) (bound b hb)
          rw [absent a ha b hb e,one] at h
          omega
      _ = 1 := by simp [hb]

/-- A common pairwise union yields a clique inequality valid in the binary
model. For cliques of size three or more, this is stronger than simply
summing the pairwise LP relaxations when the common join is absent. -/
theorem shapeLPModel_commonUnionClique {n s H S} (M : ShapeLPModel n s H S)
    (C : Finset ℕ) (u : ℕ) (bound : ∀ a∈C, a<2^n)
    (same : ∀ a∈C, ∀ b∈C, a≠b → a ||| b = u) :
    ∑ a ∈ C, M.v a ≤ 1 + ((C.card:ℤ)-1) * M.v u := by
  rcases M.binary u with h | h
  · rw [h,mul_zero,add_zero]
    exact shapeLPModel_exclusionClique M C bound
      (fun a ha b hb ne => (same a ha b hb ne).symm ▸ h)
  · rw [h,mul_one,add_sub_cancel]
    have le : ∑ a ∈ C, M.v a ≤ ∑ _ ∈ C, (1:ℤ) := by
      apply sum_le_sum
      intro a _
      rcases M.binary a with r|r <;> omega
    simpa using le

def commonCliqueCoeff (C : Finset ℕ) (u j : ℕ) : ℤ :=
  (if j∈C then 1 else 0) - ((C.card:ℤ)-1)*indicator u j

theorem lpEval_commonCliqueCoeff {n : ℕ} (C : Finset ℕ) (u : ℕ) (v : ℕ → ℤ)
    (hu : u < 2^n) (bound : ∀ a∈C, a<2^n) :
    lpEval n v (commonCliqueCoeff C u) =
      (∑ a ∈ C, v a) - ((C.card:ℤ)-1)*v u := by
  classical
  have ec : (range (2^n)).filter (· ∈ C) = C := by
    ext a
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun h => ⟨bound a h,h⟩⟩
  have es : (∑ j ∈ range (2^n), (if j∈C then (1:ℤ) else 0) * v j) =
      ∑ a ∈ C, v a := by
    simp only [ite_mul,one_mul,zero_mul]
    rw [← sum_filter,ec]
  have eu : (∑ j ∈ range (2^n), indicator u j * v j) = v u := by
    simp only [indicator,ite_mul,one_mul,zero_mul]
    rw [sum_ite_eq,if_pos (mem_range.mpr hu)]
  unfold lpEval commonCliqueCoeff
  simp only [sub_mul,mul_assoc,sum_sub_distrib,es,←mul_sum,eu]

/-- Add a common-union clique constraint to a verified linear certificate. -/
theorem lpCommonClique_rowValid {n s H S} (M : ShapeLPModel n s H S)
    (C : Finset ℕ) (u : ℕ) (hu : u < 2^n) (bound : ∀ a∈C, a<2^n)
    (same : ∀ a∈C, ∀ b∈C, a≠b → a ||| b = u) :
    lpEval n M.v (commonCliqueCoeff C u) ≤ 1 := by
  rw [lpEval_commonCliqueCoeff C u M.v hu bound]
  have h := shapeLPModel_commonUnionClique M C u bound same
  exact sub_le_iff_le_add.mpr h

#print axioms lpCommonClique_rowValid
#print axioms shapeLPModel_exclusionClique
#print axioms shapeLPModel_commonUnionClique
end UnionClosedBoundary.FiniteMask
