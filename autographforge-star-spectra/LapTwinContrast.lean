import LapSingleEdgeRankOne

open Matrix SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edgeContrast_as_sub {a b : V} (ne : a≠b) (j : V) :
    edgeContrast a b j=(if j=a then 1 else 0) - (if j=b then 1 else 0) := by
  by_cases e : j=a
  · subst j
    simp [edgeContrast,ne]
  · by_cases f : j=b <;> simp [edgeContrast,e,f,ne.symm]

theorem twin_contrast_mulVec {a b : V} (ne : a≠b) (twins : ∀ j,G.Adj a j↔G.Adj b j) :
    (G.lapMatrix ℝ).mulVec (edgeContrast a b)=(G.degree a:ℝ) • edgeContrast a b := by
  have ns : G.neighborFinset a=G.neighborFinset b := by
    ext j
    exact (G.mem_neighborFinset a j).trans ((twins j).trans (G.mem_neighborFinset b j).symm)
  have deg : G.degree b=G.degree a := by
    simpa only [card_neighborFinset_eq_degree] using congrArg Finset.card ns.symm
  have sums (i : V) : ∑ j∈G.neighborFinset i,edgeContrast a b j=0 := by
    simp only [edgeContrast_as_sub ne,sum_sub_distrib,sum_ite_eq',sum_const_zero]
    have eq : a∈G.neighborFinset i ↔ b∈G.neighborFinset i := by
      rw [mem_neighborFinset,mem_neighborFinset]
      exact (G.adj_comm i a).trans ((twins i).trans (G.adj_comm b i))
    by_cases h : a∈G.neighborFinset i
    · simp [h,eq.mp h]
    · simp [h,not_congr eq |>.mp h]
  funext i
  rw [lapMatrix_mulVec_apply,sums,sub_zero]
  change (G.degree i:ℝ)*edgeContrast a b i=(G.degree a:ℝ)*edgeContrast a b i
  by_cases e : i=a
  · subst i
    rfl
  · by_cases f : i=b
    · subst i
      rw [deg]
    · simp [edgeContrast,e,f,ne.symm]

theorem edge_contrast_norm {a b : V} (ne : a≠b) :
    (edgeContrast a b) ⬝ᵥ (edgeContrast a b)=2 := by
  have sq (j : V) : edgeContrast a b j*edgeContrast a b j=
      (if j=a then 1 else 0)+(if j=b then 1 else 0) := by
    by_cases h : j=a
    · subst j
      simp [edgeContrast,ne]
    · by_cases h' : j=b <;> simp [edgeContrast,h,h',ne.symm]
  calc
    _ = ∑ j : V,((if j=a then 1 else 0)+(if j=b then 1 else 0)) :=
      Finset.sum_congr rfl fun j _=>sq j
    _ = 2 := by simp [sum_add_distrib,one_add_one_eq_two]

#print axioms twin_contrast_mulVec
end LapComplement
