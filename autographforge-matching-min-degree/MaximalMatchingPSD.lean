import MaximumMatchingAugment
import CographPSD

namespace MaximumMatchingAugment.MaximalMatchingPSD
open SimpleGraph Finset MatchingTotal
open scoped Sym2
open private trace_of_independent from CographPSD

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem maximum_used_card {M : Family V} (sub : M⊆edges G) (mat : Matching M) :
    (used M).card=2*M.card := by
  classical
  unfold used
  change (M.biUnion (fun e=>e)).card=2*M.card
  rw [card_biUnion mat]
  calc
    _ = ∑ _p∈M,2 := sum_congr rfl fun p hp=>by
      obtain ⟨a,b,e,rfl⟩ := (edge_iff' G _).mp (sub hp)
      exact card_pair e.ne
    _ = _ := by simp [Nat.mul_comm]

theorem unmatched_independent {M : Family V} (m : MaxMatching (edges G) M) :
    CographPSD.Independent G (univ\used M) := by
  intro a ha b hb e
  have E : ({a,b}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨a,b,e,rfl⟩
  obtain ⟨p,hp,hit⟩ := m.2.2 _ E
  obtain ⟨v,v1,v2⟩ := not_disjoint_iff.mp hit
  have hu : v∈used M := mem_used.mpr ⟨p,hp,v2⟩
  rcases (show v=a ∨ v=b by simpa using v1) with rfl|rfl
  · exact (mem_sdiff.mp ha).2 hu
  · exact (mem_sdiff.mp hb).2 hu

theorem psd_bound_with_isolates {M : Family V} (m : MaxMatching (edges G) M) :
    CographPSD.psdNumber G≤2*M.card+(CographPSD.isolates G).card := by
  classical
  let S := used M∪CographPSD.isolates G
  let U := (univ:Finset V)\S
  have sub : U⊆univ\used M := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun hv'=> (mem_sdiff.mp hv).2 (mem_union_left _ hv')⟩
  have indep : CographPSD.Independent G U :=
    fun a ha b hb=>unmatched_independent G m a (sub ha) b (sub hb)
  have noiso (v : V) (hv : v∈U) : ∃ w,G.Adj v w := by
    by_contra bad
    apply (mem_sdiff.mp hv).2
    apply mem_union_right
    simpa only [CographPSD.isolates,mem_filter,mem_univ,true_and] using bad
  have trace : CographPSD.Trace G U := trace_of_independent U indep noiso
  have ub : CographPSD.psdNumber G≤S.card := Nat.sInf_le
    (s:={n | ∃ W : Finset V,W.card=n ∧ CographPSD.Trace G (univ\W)}) ⟨S,rfl,trace⟩
  have ct : S.card ≤ (used M).card+(CographPSD.isolates G).card := card_union_le _ _
  rw [maximum_used_card G m.1 m.2.1] at ct
  exact ub.trans ct

theorem psd_bound {M : Family V} (m : MaxMatching (edges G) M)
    (hi : ∀ a,∃ b,G.Adj a b) : CographPSD.psdNumber G≤2*M.card := by
  have empty : CographPSD.isolates G=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hn : ¬∃ w,G.Adj v w := by
      simpa only [CographPSD.isolates,mem_filter,mem_univ,true_and] using hv
    exact hn (hi v)
  simpa only [empty,card_empty,add_zero] using psd_bound_with_isolates G m

theorem row5175_5176 [Nontrivial V] {M : Family V} (m : MaxMatching (edges G) M)
    (h : 2*M.card<CographPSD.psdNumber G) : ¬G.Connected := by
  intro conn
  have nbr (v : V) : ∃ w,G.Adj v w := by
    obtain ⟨w,ne⟩ := exists_ne v
    obtain ⟨p⟩ := conn v w
    cases p with
    | nil => exact (ne rfl).elim
    | cons e _ => exact ⟨_,e⟩
  exact not_lt_of_ge (psd_bound G m nbr) h

#print axioms psd_bound_with_isolates
#print axioms row5175_5176
end MaximumMatchingAugment.MaximalMatchingPSD
