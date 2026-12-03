import NonnegativeMatrixRayleigh
import ColorModeSpectralBound
import Mathlib.Analysis.Matrix.Spectrum

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem real_symmetric_greatest_root [Nonempty V] (A : Matrix V V ℝ) (sym : A.IsHermitian) :
    ∃ r : ℝ, IsGreatest {a : ℝ | A.charpoly.IsRoot a} r := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let P := A.charpoly
  have pn : P≠0 := (Matrix.charpoly_monic _).ne_zero
  have hit : P.IsRoot (sym.eigenvalues v) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp (sym.eigenvalues_mem_spectrum_real v)
  let R := P.roots.toFinset
  have rr (a : ℝ) : a∈R ↔ P.IsRoot a := Multiset.mem_toFinset.trans (Polynomial.mem_roots pn)
  have ex : R.Nonempty := ⟨_,(rr _).mpr hit⟩
  exact ⟨R.max' ex,(rr _).mp (Finset.max'_mem _ _),fun a h=>Finset.le_max' _ a ((rr a).mpr h)⟩

theorem adjacency_nonnegative (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0≤(G.adjMatrix ℝ) i j := by
  rw [adjMatrix_apply]
  split <;> norm_num

theorem adjacency_peak_is_radius (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ)
    (peak : IsGreatest {a : ℝ | (G.adjMatrix ℝ).charpoly.IsRoot a} r) :
    0≤r ∧ ∀ a : ℝ,(G.adjMatrix ℝ).charpoly.IsRoot a → |a|≤r := by
  have ub := nonnegative_abs_root_le (G.adjMatrix ℝ) (G.isHermitian_adjMatrix (R:=ℝ))
    (adjacency_nonnegative G)
  have f (a : ℝ) (h : (G.adjMatrix ℝ).charpoly.IsRoot a) : |a|≤r :=
    ub a r h (fun t ht=>peak.2 ht)
  exact ⟨(abs_nonneg r).trans (f r peak.1),f⟩

/-- The modulus of any adjacency root is bounded by the coloring estimate.
This formulation does not require the caller to define the spectral radius. -/
theorem colorable_bound_abs_root [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : G.Coloring (Fin k)) (kn : 1<k)
    (a s : ℝ) (rt : (G.adjMatrix ℝ).charpoly.IsRoot a)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s) :
    (k:ℝ)*|a|≤((k:ℝ)-1)*s := by
  obtain ⟨r,peak⟩ := real_symmetric_greatest_root (G.adjMatrix ℝ)
    (G.isHermitian_adjMatrix (R:=ℝ))
  have p := (adjacency_peak_is_radius G r peak).2 a rt
  exact (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg k)).trans
    (colorable_bound_times_colors_minus_one G c kn r s peak.1 ub)

#print axioms colorable_bound_abs_root
end LapComplement
