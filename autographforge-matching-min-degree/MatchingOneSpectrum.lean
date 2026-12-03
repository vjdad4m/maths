import MatchingOneCenter
import LapMaxDegreeSpectralBound

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal Matrix Polynomial
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem center_spectrum_bound (c : V) (center : ∀ a b,G.Adj a b → a=c ∨ b=c)
    (dc : G.degree c≤3) (a : ℝ) (root : (G.adjMatrix ℝ).charpoly.IsRoot a) : |a|≤2 := by
  by_cases az : a=0
  · simp [az]
  obtain ⟨f,act,nonzero⟩ := (LapComplement.root_iff_nonzero_vector (G.adjMatrix ℝ) a).mp root
  have coord (v : V) : (∑ w∈G.neighborFinset v,f w)=a*f v := by
    have h := congrFun act v
    change (G.adjMatrix ℝ).mulVec f v=a*f v at h
    rwa [adjMatrix_mulVec_apply] at h
  have outside (v : V) (vc : v≠c) : a*f v = if G.Adj v c then f c else 0 := by
    have N : G.neighborFinset v = if G.Adj v c then {c} else ∅ := by
      ext w
      rw [G.mem_neighborFinset]
      by_cases h : G.Adj v c
      · simp only [if_pos h,mem_singleton]
        exact ⟨fun e => (center v w e).resolve_left vc,fun e=>e.symm ▸ h⟩
      · simp only [if_neg h,notMem_empty,iff_false]
        intro e
        exact h ((center v w e).resolve_left vc ▸ e)
    rw [←coord v,N]
    by_cases h : G.Adj v c <;> simp [h]
  have fc : f c≠0 := by
    intro z
    apply nonzero
    funext v
    by_cases e : v=c
    · simpa [e] using z
    · have h := outside v e
      simp only [z,ite_self] at h
      exact (mul_eq_zero.mp h).resolve_left az
  have eq : a^2*f c=(G.degree c:ℝ)*f c := by
    calc
      _ = a*(a*f c) := by ring
      _ = a*(∑ w∈G.neighborFinset c,f w) := congrArg (a*·) (coord c).symm
      _ = ∑ w∈G.neighborFinset c,a*f w := by rw [mul_sum]
      _ = ∑ _w∈G.neighborFinset c,f c := by
        apply sum_congr rfl
        intro w h
        have z := (G.mem_neighborFinset _ _).mp h
        rw [outside w z.ne.symm,if_pos z.symm]
      _ = _ := by rw [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]
  have a2 : a^2=(G.degree c:ℝ) := mul_right_cancel₀ fc eq
  have d : (G.degree c:ℝ)≤3 := by exact_mod_cast dc
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a+2)],by nlinarith [sq_nonneg (a-2)]⟩

theorem subcubic_spectrum_matching {M : Family V} (m : IsMaximum G M)
    (sub : ∀ v,G.degree v≤3) (a : ℝ) (root : (G.adjMatrix ℝ).charpoly.IsRoot a) :
    |a|≤(M.card:ℝ)+1 := by
  classical
  by_cases big : 2≤M.card
  · have C := LapComplement.adjacency_abs_le_degree_cap G 3 sub root
    have D : (2:ℝ)≤M.card := by exact_mod_cast big
    norm_num at C
    linarith
  by_cases none : M.card=0
  · have deg (v) : G.degree v≤0 := by
      rw [←G.card_neighborFinset_eq_degree]
      by_contra! h
      obtain ⟨w,hw⟩ := card_pos.mp h
      have := one_le_of_edge G m ((G.mem_neighborFinset _ _).mp hw)
      omega
    have C := LapComplement.adjacency_abs_le_degree_cap G 0 deg root
    simp only [Nat.cast_zero] at C
    simpa [none] using C.trans (show (0:ℝ)≤1 by norm_num)
  have one : M.card=1 := by omega
  have C : |a|≤2 := by
    by_cases small : ∀ v,G.degree v≤2
    · exact LapComplement.adjacency_abs_le_degree_cap G 2 small root
    · push Not at small
      obtain ⟨c,large⟩ := small
      exact center_spectrum_bound G c (fun _ _ e=>incident_of_small_matching G m one.le large e)
        (sub c) a root
  rw [one,Nat.cast_one,show (1:ℝ)+1=2 by norm_num]
  exact C

theorem row5071 {M : Family V} (m : IsMaximum G M) {a : ℝ}
    (root : (G.adjMatrix ℝ).charpoly.IsRoot a) (bad : (M.card:ℝ) < |a| - 1) :
    ¬G.maxDegree≤3 := by
  intro h
  have cap := subcubic_spectrum_matching G m (fun v => (G.degree_le_maxDegree v).trans h) a root
  linarith

#print axioms row5071
#print axioms subcubic_spectrum_matching
end MaximumMatchingAugment
