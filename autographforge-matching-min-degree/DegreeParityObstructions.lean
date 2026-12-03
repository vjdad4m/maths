import DegreeColoringThresholds
import TreeCherryZeroForcing

namespace MaximumMatchingAugment.DegreeParityObstructions
open SimpleGraph
variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem max_even_of_even_degrees (h : ∀ a, Even (G.degree a)) : Even G.maxDegree := by
  cases isEmpty_or_nonempty V
  · rw [maxDegree_of_subsingleton]
    exact ⟨0,rfl⟩
  · obtain ⟨a,ha⟩ := G.exists_maximal_degree_vertex
    rw [ha]
    exact h a

theorem row5131_5132 {k : ℕ} (h : G.maxDegree+1=2*k) :
    ¬∀ a, Even (G.degree a) := by
  intro evenDeg
  obtain ⟨w,hw⟩ := max_even_of_even_degrees G evenDeg
  omega

theorem cubic_not_even_max [Nonempty V] {k : ℕ} (h : G.maxDegree=2*k) :
    ¬G.IsRegularOfDegree 3 := by
  intro c
  rw [c.maxDegree_eq] at h
  omega

theorem degree_four_thirds_subcubic {c : ℕ} (pos : 0<c)
    (h : 3*G.maxDegree=4*c) : ¬∀ a,G.degree a≤3 := by
  intro s
  have q := G.maxDegree_le_of_forall_degree_le 3 s
  omega

theorem row5134 [Nonempty V] {c : ℕ} (hc : G.chromaticNumber=(c:ℕ∞))
    (h : 3*G.maxDegree=4*c) : ¬G.IsBipartite := by
  intro b
  have col : G.Colorable 2 := b
  have p := col.chromaticNumber_pos
  have bnd := col.chromaticNumber_le
  rw [hc] at p bnd
  have t : 0<c := by exact_mod_cast p
  have k : c≤2 := by exact_mod_cast bnd
  omega

theorem row5135 [Nonempty V] {c : ℕ} (h : 3*G.maxDegree=4*c) :
    ¬G.IsRegularOfDegree 3 := by
  intro q
  rw [q.maxDegree_eq] at h
  omega

theorem row5136 [Nonempty V] {c : ℕ} (hc : G.chromaticNumber=(c:ℕ∞))
    (h : 3*G.maxDegree=4*c) : ¬∀ a,G.degree a≤3 := by
  have p := (G.colorable_of_fintype).chromaticNumber_pos
  rw [hc] at p
  exact degree_four_thirds_subcubic G (by exact_mod_cast p) h

theorem row5137 [Nonempty V] {c : ℕ} (hc : G.chromaticNumber=(c:ℕ∞))
    (h : 3*G.maxDegree=4*c) : ¬G.IsTree :=
  fun t=>row5134 G hc h t.isAcyclic.isBipartite

theorem row5145_counterexample :
    TreeCherryZeroForcing.graph.IsTree ∧
    2*TreeCherryZeroForcing.graph.maxDegree≤TreeCherryZeroForcing.zeroForcingNumber := by
  rw [TreeCherryZeroForcing.max_degree]
  exact ⟨TreeCherryZeroForcing.tree,by simpa using TreeCherryZeroForcing.zf_lower⟩

#print axioms row5131_5132
#print axioms cubic_not_even_max
#print axioms degree_four_thirds_subcubic
#print axioms row5134
#print axioms row5135
#print axioms row5136
#print axioms row5137
#print axioms row5145_counterexample
end MaximumMatchingAugment.DegreeParityObstructions
