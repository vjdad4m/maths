import BipartiteMatchingCover

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem regular_hall (A : Finset V) {d : ℕ}
    (reg : G.IsRegularOfDegree d) (dpos : 0<d) (S : Finset A) :
    S.card≤(S.biUnion fun a=>G.neighborFinset a.val).card := by
  classical
  let R := S.biUnion fun a=>G.neighborFinset a.val
  have countX (a : A) (ha : a∈S) : (∑ y∈R,if G.Adj a.val y then 1 else 0)=d := by
    have eq : R.filter (G.Adj a.val)=G.neighborFinset a.val := by
      ext y
      simp only [mem_filter,G.mem_neighborFinset]
      exact ⟨And.right,fun e=>⟨mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr e⟩,e⟩⟩
    rw [Finset.sum_boole,eq,G.card_neighborFinset_eq_degree,reg a.val]
    simp
  have countY (y : V) : (∑ a∈S,if G.Adj a.val y then 1 else 0)≤d := by
    let j : A ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    have e : (S.filter fun a=>G.Adj a.val y).map j⊆ G.neighborFinset y := by
      intro x hx
      obtain ⟨a,h,rfl⟩ := mem_map.mp hx
      exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.symm
    have h := card_le_card e
    rw [card_map,G.card_neighborFinset_eq_degree,reg y] at h
    simpa only [Finset.sum_boole,Nat.cast_id] using h
  have counts : S.card*d≤R.card*d := by
    calc
      _ = ∑ _a∈S,d := by simp
      _ = ∑ a∈S,∑ y∈R,if G.Adj a.val y then 1 else 0 := sum_congr rfl fun a ha=>(countX a ha).symm
      _ = ∑ y∈R,∑ a∈S,if G.Adj a.val y then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _y∈R,d := sum_le_sum fun y _=>countY y
      _ = _ := by simp
  by_contra! h
  exact (not_lt_of_ge counts) (Nat.mul_lt_mul_of_pos_right h dpos)

/-- In every finite regular graph of positive degree, some matching
saturates any prescribed independent set. -/
theorem independent_card_le_regular_matching {M : Family V} (m : IsMaximum G M)
    {d : ℕ} (reg : G.IsRegularOfDegree d) (dpos : 0<d) {A : Finset V}
    (indep : G.IsIndepSet (A:Set V)) : A.card≤M.card := by
  classical
  let t (a : A) := G.neighborFinset a.val
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp
    (regular_hall G A reg dpos)
  let P : Finset A := univ
  let f' (x : P) := f x.val
  have fi : Function.Injective f' := fun _ _ h=>Subtype.ext (inj h)
  have e (x : P) : G.Adj x.val.val (f' x) := (G.mem_neighborFinset _ _).mp (mem x.val)
  have off (x : P) : f' x∉A := by
    intro h
    have a : x.val.val ∈ (A:Set V) := x.val.property
    have b : f' x ∈ (A:Set V) := h
    exact indep a b (e x).ne (e x)
  simpa only [P,card_univ,Fintype.card_coe] using partial_matching_le G m A P f' fi e off

theorem row5073 {M : Family V} (m : IsMaximum G M) {A : Finset V}
    (indep : G.IsIndepSet (A:Set V)) (bad : M.card<A.card) :
    ¬G.IsRegularOfDegree 3 := by
  intro r
  exact (not_lt_of_ge (independent_card_le_regular_matching G m r (by decide) indep)) bad

theorem row5095 {M : Family V} (m : IsMaximum G M) {A : Finset V}
    (indep : G.IsIndepSet (A:Set V)) (ne : A.Nonempty) (eq : 2*M.card=A.card) :
    ¬∃ d,G.IsRegularOfDegree d := by
  rintro ⟨d,r⟩
  by_cases zero : d=0
  · have empty : M=∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp=>?_
      obtain ⟨x,y,e,h⟩ := (edge_iff' G _).mp (m.1 hp)
      have pos := (G.degree_pos_iff_exists_adj x).mpr ⟨y,e⟩
      rw [r x,zero] at pos
      omega
    have h := card_pos.mpr ne
    rw [empty,card_empty] at eq
    omega
  · have le := independent_card_le_regular_matching G m r (by omega) indep
    have h := card_pos.mpr ne
    omega

#print axioms row5095
#print axioms row5073
end MaximumMatchingAugment
