import MatchingRegularEdgeCover
import ClawFreeCoverSharp
import RegularIndependentMatching
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem regular_positive_order_bound {M : Family V} (m : IsMaximum G M)
    {d : ℕ} (reg : G.IsRegularOfDegree d) (pos : 0<d) :
    Fintype.card V≤3*M.card := by
  have iso (v : V) : ∃ w,G.Adj v w :=
    (G.degree_pos_iff_exists_adj v).mp (show 0<G.degree v from (reg v).symm ▸ pos)
  have unmatched := unmatched_le_matching_regular G m reg iso
  have count := card_sdiff_add_card_eq_card (subset_univ (used M))
  rw [card_univ,used_card_eq G m] at count
  omega

theorem row5090 {M : Family V} (m : IsMaximum G M)
    (eq : 3*M.card+1=G.edgeFinset.card) : ¬∃ d,G.IsRegularOfDegree d := by
  rintro ⟨d,r⟩
  have dr (x : V) : G.degree x=d := r x
  have hh := G.sum_degrees_eq_twice_card_edges
  simp only [dr,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at hh
  by_cases dz : d=0
  · rw [dz,Nat.mul_zero] at hh
    omega
  by_cases lo : d≤2
  · have C := regular_positive_order_bound G m r (by omega)
    have h := Nat.mul_le_mul_left (Fintype.card V) lo
    omega
  by_cases d3 : d=3
  · rw [d3] at hh
    omega
  have h : 0<G.edgeFinset.card := by omega
  obtain ⟨e,he⟩ := card_pos.mp h
  induction e using Sym2.inductionOn with
  | _ x y =>
    have xv := G.degree_lt_card_verts x
    rw [dr] at xv
    have H := Nat.mul_le_mul_left (Fintype.card V) (show 4≤d by omega)
    have le : 2*M.card≤Fintype.card V := (used_card_eq G m).symm ▸ card_le_univ (used M)
    omega

theorem row5096 {M : Family V} (m : IsMaximum G M) {A : Finset V}
    (ne : A.Nonempty) (indep : G.IsIndepSet (A:Set V)) (eq : 3*M.card=2*A.card) :
    ¬∃ d,G.IsRegularOfDegree d := by
  rintro ⟨d,r⟩
  have nA := card_pos.mpr ne
  by_cases zero : d=0
  · have empty : M=∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp=>?_
      obtain ⟨x,y,e,h⟩ := (edge_iff' G _).mp (m.1 hp)
      have pos := (G.degree_pos_iff_exists_adj x).mpr ⟨y,e⟩
      rw [r x,zero] at pos
      omega
    rw [empty,card_empty] at eq
    omega
  · have h := independent_card_le_regular_matching G m r (by omega) indep
    omega

theorem row5093 [Nonempty V] {M : Family V} (m : IsMaximum G M)
    {A : Finset V} (ann : (∑ x∈A,G.degree x)≤G.edgeFinset.card)
    (maxA : ∀ B : Finset V,(∑ x∈B,G.degree x)≤G.edgeFinset.card → B.card≤A.card)
    (eq : 2*M.card=A.card) : ¬∃ d,G.IsRegularOfDegree d := by
  rintro ⟨d,r⟩
  have dr (v : V) : G.degree v=d := r v
  have nv : 0<Fintype.card V := Fintype.card_pos
  by_cases dz : d=0
  · have amax := maxA univ (by simp [dr,dz])
    have empty : M=∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp=>?_
      obtain ⟨x,y,e,h⟩ := (edge_iff' G _).mp (m.1 hp)
      have pos := (G.degree_pos_iff_exists_adj x).mpr ⟨y,e⟩
      rw [r x,dz] at pos
      omega
    rw [card_univ] at amax
    rw [empty,card_empty] at eq
    omega
  have dp : 0<d := by omega
  have lim := regular_positive_order_bound G m r dp
  have H := G.sum_degrees_eq_twice_card_edges
  simp only [dr,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at H
  simp only [dr,sum_const,nsmul_eq_mul,Nat.cast_id,←eq] at ann
  have hfour : 4*M.card≤Fintype.card V := by
    by_contra! h
    have v := Nat.mul_lt_mul_of_pos_right h dp
    rw [H] at v
    have a2 := Nat.mul_le_mul_left 2 ann
    have eqm : 2*(2*M.card*d)=4*M.card*d := by simp [←Nat.mul_assoc]
    rw [eqm] at a2
    omega
  omega

#print axioms row5090
#print axioms row5093
#print axioms row5096
end MaximumMatchingAugment
