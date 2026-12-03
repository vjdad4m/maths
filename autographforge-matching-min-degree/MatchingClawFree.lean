import MaximumMatchingAugment
import ClawFreeTreePath

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A maximum matching in a claw-free graph has size at least half the
degree of each vertex, even without any connectedness assumption. -/
theorem claw_bound_vertex (claw : ClawFreeTree.ClawFree G) {M : Family V}
    (m : IsMaximum G M) (v : V) : G.degree v≤2*M.card := by
  classical
  let N := G.neighborFinset v
  let B := (edges G).filter (fun p=>p⊆N)
  let L := B.powerset.filter Matching
  obtain ⟨Q,hQ,hq⟩ := exists_max_image L Finset.card (show L.Nonempty from
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Matching]⟩⟩)
  obtain ⟨b,matchQ⟩ := mem_filter.mp hQ
  have qB := mem_powerset.mp b
  have good (p) (hp : p∈Q) : p∈edges G ∧ p⊆N := mem_filter.mp (qB hp)
  have sub : used Q⊆N := by
    intro x hx
    obtain ⟨p,hp,h⟩ := mem_used.mp hx
    exact (good p hp).2 h
  have ve : v∉used Q := fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp (sub h))
  have cov : (used Q).card ≤ 2*Q.card := by
    calc
      _ ≤ ∑ p∈Q,p.card := card_biUnion_le
      _ = ∑ _p∈Q, 2 := sum_congr rfl fun p hp=>by
        obtain ⟨a,b,e,rfl⟩ := (edge_iff' G _).mp (good p hp).1
        simp [e.ne]
      _ = _ := by simp [Nat.mul_comm]
  let R := N \ used Q
  have deg : R.card + (used Q).card = G.degree v := by
    rw [←G.card_neighborFinset_eq_degree]
    exact card_sdiff_add_card_eq_card sub
  have f (x y : V) (hx : x∉used Q) (hy : y∉used Q) {p : Finset V}
      (eq : p={x,y}) : ∀ q∈Q, Disjoint p q := by
    subst p
    intro q hq'
    rw [Finset.disjoint_left]
    intro a ha hq''
    rcases (show a=x ∨ a=y by simpa using ha) with rfl|rfl
    · exact not_mem_used_of_mem hx hq' hq''
    · exact not_mem_used_of_mem hy hq' hq''
  have independ (x y : V) (hx : x∈R) (hy : y∈R) : ¬G.Adj x y := by
    intro adj
    let p : Finset V := {x,y}
    have ne : p∉Q := fun h => not_mem_used_of_mem (mem_sdiff.mp hx).2 h (by simp [p])
    have e : p∈edges G := (edge_iff' G _).mpr ⟨x,y,adj,rfl⟩
    have ep : p∈B := mem_filter.mpr ⟨e,by
      intro i hi
      rcases (show i=x ∨ i=y by simpa [p] using hi) with rfl|rfl
      · exact (mem_sdiff.mp hx).1
      · exact (mem_sdiff.mp hy).1⟩
    have max := hq (insert p Q) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ep qB),
      add_matching matchQ (f x y (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 rfl)⟩)
    rw [card_insert_of_notMem ne] at max
    omega
  have rc : R.card≤2 := by
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
    have adj (x : V) (hx : x∈R) : G.Adj v x := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1
    rcases claw v a b c (adj a ha) (adj b hb) (adj c hc) ab ac bc with e|e|e
    · exact independ a b ha hb e
    · exact independ a c ha hc e
    · exact independ b c hb hc e
  have subQ : Q⊆edges G := fun p hp => (good p hp).1
  by_cases rN : R.Nonempty
  · obtain ⟨x,hx⟩ := rN
    let p : Finset V := {v,x}
    have ne : p∉Q := fun h => not_mem_used_of_mem ve h (by simp [p])
    have e : p∈edges G := (edge_iff' G _).mpr ⟨v,x,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1,rfl⟩
    have max := m.2.2 (insert p Q) (insert_subset e subQ)
      (add_matching matchQ (f v x ve (mem_sdiff.mp hx).2 rfl))
    rw [card_insert_of_notMem ne] at max
    omega
  · have zr : R.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp rN)
    have max := m.2.2 _ subQ matchQ
    omega

theorem row5056 {M : Family V} (m : IsMaximum G M) (bad : 2*M.card<G.maxDegree) :
    ¬ClawFreeTree.ClawFree G := by
  intro claw
  have cap := G.maxDegree_le_of_forall_degree_le _ (claw_bound_vertex G claw m)
  omega

#print axioms row5056
end MaximumMatchingAugment
