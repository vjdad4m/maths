import MaximalEdgeBudget
import Mathlib.Tactic.Ring

namespace MaximumMatchingAugment.RegularMatchingEquality
open SimpleGraph Finset MatchingTotal
open scoped Sym2
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def internal (M : Family V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e=>e.toFinset⊆used M)

def induced_on_endpoints (M : Family V) : Prop :=
  ∀ a b,G.Adj a b → a∈used M → b∈used M → ({a,b}:Finset V)∈M

private theorem matching_subset_internal {M : Family V} (m : MaxMatching (edges G) M) :
    M⊆(internal G M).image Sym2.toFinset := by
  intro p hp
  obtain ⟨a,b,ab,rfl⟩ := (edge_iff' G _).mp (m.1 hp)
  refine mem_image.mpr ⟨s(a,b),mem_filter.mpr ⟨G.mem_edgeFinset.mpr ab,?_⟩,Sym2.toFinset_mk_eq⟩
  rw [Sym2.toFinset_mk_eq]
  exact fun v hv=>mem_used.mpr ⟨_,hp,hv⟩

private theorem support_injective : Set.InjOn Sym2.toFinset (G.edgeFinset : Set (Sym2 V)) := by
  intro p hp q hq h
  induction p using Sym2.inductionOn with
  | _ a b =>
    induction q using Sym2.inductionOn with
    | _ c d =>
      have ab := (G.mem_edgeFinset.mp hp).ne
      rw [Sym2.toFinset_mk_eq,Sym2.toFinset_mk_eq] at h
      have ac : a∈({c,d}:Finset V) := h ▸ mem_insert_self _ _
      have bc : b∈({c,d}:Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases (show a=c ∨ a=d by simpa using ac) with u|u <;>
      rcases (show b=c ∨ b=d by simpa using bc) with v|v
      · exact (ab (u.trans v.symm)).elim
      · subst c d
        rfl
      · subst c d
        exact Sym2.eq_swap
      · exact (ab (u.trans v.symm)).elim

private theorem internal_image_card (M : Family V) :
    ((internal G M).image Sym2.toFinset).card=(internal G M).card := by
  apply card_image_of_injOn
  intro a ha b hb
  exact support_injective G (mem_filter.mp ha).1 (mem_filter.mp hb).1

theorem internal_card_lower {M : Family V} (m : MaxMatching (edges G) M) :
    M.card≤(internal G M).card := by
  have E := card_le_card (matching_subset_internal G m)
  rwa [internal_image_card] at E

theorem no_extra_edges_iff {M : Family V} (m : MaxMatching (edges G) M) :
    (internal G M).card=M.card ↔ induced_on_endpoints G M := by
  constructor
  · intro eq a b ab ha hb
    have comp := eq_of_subset_of_card_le (matching_subset_internal G m)
      (by rw [internal_image_card,eq])
    rw [comp]
    apply mem_image.mpr
    refine ⟨s(a,b),mem_filter.mpr ⟨G.mem_edgeFinset.mpr ab,?_⟩,Sym2.toFinset_mk_eq⟩
    rw [Sym2.toFinset_mk_eq]
    exact insert_subset ha (singleton_subset_iff.mpr hb)
  · intro e
    have sub : (internal G M).image Sym2.toFinset⊆M := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      induction q using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨ab,h⟩ := mem_filter.mp hq
        rw [Sym2.toFinset_mk_eq] at h ⊢
        exact e a b (G.mem_edgeFinset.mp ab) (h (mem_insert_self _ _))
          (h (mem_insert_of_mem (mem_singleton_self _)))
    have eq := Subset.antisymm sub (matching_subset_internal G m)
    nth_rw 1 [←internal_image_card G M]
    rw [eq]

private theorem left_count {M : Family V} (m : MaxMatching (edges G) M) :
    (∑ a∈(univ\used M),G.degree a)+(internal G M).card=G.edgeFinset.card := by
  classical
  let U := (univ:Finset V)\used M
  let E := G.edgeFinset
  let isIn (e : Sym2 V) := e.toFinset⊆used M
  have point (e : Sym2 V) (he : e∈E) :
      (∑ a∈U,if a∈e then (1:ℕ) else 0) = if isIn e then 0 else 1 := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have edge := G.mem_edgeFinset.mp he
      have f : U.filter (fun x=>x∈s(a,b))=({a,b}:Finset V)∩U := by
        ext x
        simp [Sym2.mem_iff,and_comm]
      rw [sum_boole,f]
      have inside_iff : isIn s(a,b) ↔ a∈used M ∧ b∈used M := by
        unfold isIn
        rw [Sym2.toFinset_mk_eq]
        exact insert_subset_iff.trans (and_congr_right (fun _=>singleton_subset_iff))
      simp only [inside_iff]
      by_cases ha : a∈used M <;> by_cases hb : b∈used M
      · have y : ({a,b}:Finset V)∩U=∅ := by ext x; simp [U]; aesop
        simp [ha,hb,y]
      · have y : ({a,b}:Finset V)∩U={b} := by ext x; simp [U]; aesop
        simp [ha,hb,y]
      · have y : ({a,b}:Finset V)∩U={a} := by ext x; simp [U]; aesop
        simp [ha,hb,y]
      · exact (MaximalMatchingPSD.unmatched_independent G m a (mem_sdiff.mpr ⟨mem_univ _,ha⟩)
          b (mem_sdiff.mpr ⟨mem_univ _,hb⟩) edge).elim
  have incident_sum (a : V) : G.degree a=∑ e∈E,if a∈e then (1:ℕ) else 0 := by
    rw [←card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,sum_boole,Nat.cast_id]
  have F : (∑ a∈U,G.degree a)=(E.filter (fun e=>¬isIn e)).card := by
    calc
      _ = ∑ a∈U,∑ e∈E,if a∈e then (1:ℕ) else 0 := sum_congr rfl fun a _=>incident_sum a
      _ = ∑ e∈E,∑ a∈U,if a∈e then (1:ℕ) else 0 := sum_comm
      _ = ∑ e∈E,if isIn e then 0 else 1 := sum_congr rfl point
      _ = _ := by
        have qq (e : Sym2 V) : (if isIn e then 0 else (1:ℕ))=if ¬isIn e then 1 else 0 := by
          by_cases h : isIn e <;> simp [h]
        simp_rw [qq]
        exact Finset.sum_boole (fun e=>¬isIn e) E
  change (∑ a∈U,G.degree a)+(E.filter isIn).card=E.card
  rw [F,add_comm]
  exact card_filter_add_card_filter_not _

theorem exact_edge_defect {M : Family V} (m : MaxMatching (edges G) M)
    {d : ℕ} (p : 0<d) (reg : G.IsRegularOfDegree d) :
    2*(2*d-1)*M.card=Fintype.card V*d+2*((internal G M).card-M.card) := by
  have e := left_count G m
  have hand := G.sum_degrees_eq_twice_card_edges
  have dr (x : V) : G.degree x=d := reg x
  simp only [dr,sum_const,nsmul_eq_mul,Nat.cast_id] at e hand
  rw [card_univ] at hand
  have n := card_sdiff_add_card_eq_card (subset_univ (used M))
  rw [MaximalMatchingPSD.maximum_used_card G m.1 m.2.1,card_univ] at n
  have n' := congrArg (fun z : ℕ=>z*d) n
  rw [Nat.add_mul] at n'
  have dex := internal_card_lower G m
  have str : 2*(2*d-1)*M.card+2*M.card=2*(2*M.card*d) := by
    calc
      _ = 2*((2*d-1+1)*M.card) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤2*d)]; ring
  omega

theorem regular_ratio_equality {M N : Family V} (m : MaxMatching (edges G) M)
    (n : N⊆edges G) (mat : Matching N) {d : ℕ} (p : 0<d) (reg : G.IsRegularOfDegree d) :
    (2*d-1)*M.card=d*N.card ↔
      induced_on_endpoints G M ∧ 2*N.card=Fintype.card V := by
  have h := exact_edge_defect G m p reg
  have bound := card_le_univ (used N)
  rw [MaximalMatchingPSD.maximum_used_card G n mat] at bound
  have C : (2*N.card)*d+(Fintype.card V-2*N.card)*d=Fintype.card V*d := by
    rw [←Nat.add_mul,Nat.add_sub_of_le bound]
  have Q : 2*(2*d-1)*M.card=
      2*(d*N.card)+(Fintype.card V-2*N.card)*d+2*((internal G M).card-M.card) := by
    have e : (2*N.card)*d=2*(d*N.card) := by ring
    rw [e] at C
    exact h.trans (by rw [←C])
  constructor
  · intro eq
    have z : (Fintype.card V-2*N.card)*d=0 := by
      rw [Nat.mul_assoc 2 (2*d-1) M.card,eq] at Q
      omega
    have loose := (mul_eq_zero.mp z).resolve_right (by omega)
    have no_extra : (internal G M).card=M.card := by
      have lo := internal_card_lower G m
      rw [Nat.mul_assoc 2 (2*d-1) M.card,eq,z,add_zero] at Q
      omega
    exact ⟨(no_extra_edges_iff G m).mp no_extra,by omega⟩
  · rintro ⟨ind,full⟩
    have e := (no_extra_edges_iff G m).mpr ind
    rw [e,Nat.sub_self,Nat.mul_zero,add_zero,←full] at h
    have e' : 2*N.card*d=2*(d*N.card) := by ring
    rw [e',Nat.mul_assoc 2 (2*d-1) M.card] at h
    omega

theorem equality_order_divisibility {M N : Family V} (m : MaxMatching (edges G) M)
    (n : N⊆edges G) (mat : Matching N) {d : ℕ} (p : 0<d) (reg : G.IsRegularOfDegree d)
    (eq : (2*d-1)*M.card=d*N.card) :
    d ∣ M.card ∧ (2*(2*d-1)) ∣ Fintype.card V := by
  let k := 2*M.card-N.card
  have full := ((regular_ratio_equality G m n mat p reg).mp eq).2
  have linear : d*(2*M.card)=d*N.card+M.card := by
    calc
      _ = (2*d)*M.card := by ring
      _ = ((2*d-1)+1)*M.card := by rw [Nat.sub_add_cancel (by omega : 1≤2*d)]
      _ = _ := by rw [Nat.add_mul,eq,one_mul]
  have mm : M.card=d*k := by
    unfold k
    rw [Nat.mul_sub,linear]
    omega
  have Nval : N.card=(2*d-1)*k := by
    apply Nat.eq_of_mul_eq_mul_left p
    rw [←eq,mm]
    ring
  exact ⟨⟨k,mm⟩,⟨k,by rw [←full,Nval,Nat.mul_assoc]⟩⟩

#print axioms equality_order_divisibility
#print axioms exact_edge_defect
#print axioms regular_ratio_equality
end MaximumMatchingAugment.RegularMatchingEquality
