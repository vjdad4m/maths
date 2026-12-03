import MatchingClawEdgeCover
import MatchingDegreeBound

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSimpArgs false

private theorem matching_edge_unmatched_sum {M : Family V} (m : IsMaximum G M)
    {d : ℕ} (reg : G.IsRegularOfDegree d) {p : Finset V} (hp : p∈M) :
    (∑ x∈(univ \ used M), (picked G p x).card) ≤ d := by
  classical
  obtain ⟨a,b,ab,rfl⟩ := (edge_iff' G _).mp (m.1 hp)
  let R : Finset V := univ \ used M
  let A := R.filter fun x => G.Adj x a
  let B := R.filter fun x => G.Adj x b
  have RA : ∀ x∈A,x∉used M := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2
  have RB : ∀ x∈B,x∉used M := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2
  have inA : A⊆G.neighborFinset a := fun x h =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.symm
  have inB : B⊆G.neighborFinset b := fun x h =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.symm
  have C : (∑ x∈R, (picked G {a,b} x).card) = A.card+B.card := by
    simp only [picked_pair G _ a b ab.ne,sum_add_distrib,Finset.sum_boole,Nat.cast_id,A,B]
  change (∑ x∈R,(picked G {a,b} x).card)≤d
  rw [C]
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      have pairEq (u v : V) (hu : u∈A) (hv : v∈B) : u=v := by
        by_contra ne
        exact two_edge_augment_impossible G m (RA u hu) (RB v hv) ne hp ab.ne
          (mem_filter.mp hu).2 (mem_filter.mp hv).2
      have a1 : A.card≤1 := (card_le_card (show A⊆{y} from
        fun u hu=>mem_singleton.mpr (pairEq u y hu hy))).trans_eq (card_singleton _)
      have b1 : B.card≤1 := (card_le_card (show B⊆{x} from
        fun v hv=>mem_singleton.mpr (pairEq x v hx hv).symm)).trans_eq (card_singleton _)
      have xb : x≠b := fun eq => not_mem_used_of_mem (RA x hx) hp
        (eq.symm ▸ (mem_insert_of_mem (mem_singleton_self b)))
      have cd : ({x,b}:Finset V).card ≤ (G.neighborFinset a).card := card_le_card
        (insert_subset (inA hx) (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr ab)))
      rw [card_pair xb,G.card_neighborFinset_eq_degree,reg a] at cd
      omega
    · have hA := card_le_card inA
      rw [G.card_neighborFinset_eq_degree,reg a] at hA
      simpa [not_nonempty_iff_eq_empty.mp hb] using hA
  · have hB := card_le_card inB
    rw [G.card_neighborFinset_eq_degree,reg b] at hB
    simpa [not_nonempty_iff_eq_empty.mp ha] using hB

theorem unmatched_le_matching_regular {M : Family V} (m : IsMaximum G M)
    {d : ℕ} (reg : G.IsRegularOfDegree d) (iso : ∀ x,∃ y,G.Adj x y) :
    (univ \ used M).card≤M.card := by
  classical
  let R : Finset V := univ \ used M
  change R.card≤M.card
  by_cases he : R.Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨y,xy⟩ := iso x
    have nd : d>0 := by
      rw [←reg x,←G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨y,(G.mem_neighborFinset x y).mpr xy⟩
    have calcBound : R.card*d ≤ M.card*d := by
      calc
        _ = ∑ x∈R,G.degree x := by simp [show ∀ x,G.degree x=d from reg]
        _ ≤ ∑ x∈R,∑ p∈M,(picked G p x).card := sum_le_sum fun x hx =>
          degree_neighborhood_sum G m (mem_sdiff.mp hx).2
        _ = ∑ p∈M,∑ x∈R,(picked G p x).card := Finset.sum_comm
        _ ≤ ∑ _p∈M,d := sum_le_sum fun _ hp=>matching_edge_unmatched_sum G m reg hp
        _ = _ := by simp
    by_contra! h
    exact (not_lt_of_ge calcBound) (Nat.mul_lt_mul_of_pos_right h nd)
  · simp [not_nonempty_iff_eq_empty.mp he]

theorem row5055 {M F : Family V} (m : IsMaximum G M)
    (f : IsEdgeCover G F) (minF : ∀ E, IsEdgeCover G E → F.card≤E.card)
    (bad : 2*M.card<F.card) : ¬∃ d,G.IsRegularOfDegree d := by
  rintro ⟨d,r⟩
  have no_iso (x : V) : ∃ y,G.Adj x y := by
    have u : x∈used F := f.2 ▸ mem_univ x
    obtain ⟨p,hp,xp⟩ := mem_used.mp u
    obtain ⟨a,b,e,rfl⟩ := (edge_iff' G _).mp (f.1 hp)
    rcases (show x=a ∨ x=b by simpa using xp) with rfl|rfl
    · exact ⟨b,e⟩
    · exact ⟨a,e.symm⟩
  obtain ⟨E,e,cap⟩ := edge_cover_from_maximum G m no_iso
  have min := minF E e
  have ub := unmatched_le_matching_regular G m r no_iso
  omega

#print axioms row5055
end MaximumMatchingAugment
