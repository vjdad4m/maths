import BinaryReduction
import Packing

/-!
# Power-of-two cardinality in the even edge sets of an incidence graph

A is the edge type and B the vertex type. Each edge has two endpoints.
The selected subgraph can be disconnected.
-/

namespace Erdos64.Packing
open Finset
open scoped symmDiff Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]
variable (R : A → B → Prop) (ends : ∀ a, #(col R a) = 2)
include ends

omit [Fintype A] in
private theorem twice (x : Finset A) :
    ∑ b, #(row R x b) = #x * 2 := by
  simp only [row, card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro a _
  simpa only [col, card_filter] using ends a

omit [Fintype A] in
private theorem even_boundary (x : Finset A) : #(syn R x) % 2 = 0 := by
  have e : (∑ b, #(row R x b)) = 2 * (∑ b, #(row R x b) / 2) +
      ∑ b, (if b ∈ syn R x then 1 else 0 : ℕ) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    simp only [syn,mem_filter,mem_univ,true_and]
    split <;> omega
  have count : (∑ b, (if b ∈ syn R x then 1 else 0 : ℕ)) = #(syn R x) := by
    simp [sum_boole]
  rw [twice R ends,count] at e
  omega

/- Two edge sets agreeing on all parity checks except perhaps r
also agree at r by the handshaking lemma. -/
omit [Fintype A] in
private theorem same_boundary (r : B) (x y : Finset A)
    (h : (syn R x).erase r = (syn R y).erase r) : syn R (x ∆ y) = ∅ := by
  have hsub : syn R (x ∆ y) ⊆ {r} := by
    intro b hb
    by_cases hr : b = r
    · simp [hr]
    have e : b ∈ (syn R x).erase r ↔ b ∈ (syn R y).erase r := by rw [h]
    have e' : b ∈ syn R x ↔ b ∈ syn R y := by
      simpa only [mem_erase,and_iff_right hr] using e
    simp [syn_add,mem_symmDiff,e'] at hb
  have small := card_le_card hsub
  rw [card_singleton] at small
  have := even_boundary R ends (x ∆ y)
  exact card_eq_zero.mp (by omega)

def space : Finset (Finset A) := univ.filter (fun x => syn R x = ∅)

theorem space_large (r : B) {p : ℕ} (size : p + Fintype.card B ≤ Fintype.card A + 1) :
    2^p ≤ #(space R) := by
  let T := (univ.erase r).powerset
  let f (x : Finset A) := (syn R x).erase r
  let fibre (t : Finset B) := univ.filter (fun x => f x = t)
  have total : ∑ t ∈ T, #(fibre t) = 2^(Fintype.card A) := by
    simp only [fibre,card_filter]
    rw [sum_comm,sum_const_nat (m := 1),card_univ,Fintype.card_finset,Nat.mul_one]
    intro x _
    have ht : f x ∈ T := mem_powerset.mpr (erase_subset_erase r (subset_univ _))
    simp [ht]
  have bound (t : Finset B) (_ : t ∈ T) : #(fibre t) ≤ #(space R) := by
    rcases (fibre t).eq_empty_or_nonempty with e | ⟨y,hy⟩
    · simp [e]
    have inv (x : Finset A) : x ∆ y ∆ y = x := by
      ext a
      by_cases h : a ∈ y <;> simp [mem_symmDiff,h]
    apply card_le_card_of_injOn (fun x => x ∆ y)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,same_boundary R ends r x y
        (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)⟩
    · intro x _ z _ e
      simpa only [inv] using congrArg (fun u => u ∆ y) e
  have h := sum_mono_nat (s := T) (f := fun t => #(fibre t)) (g := fun _ => #(space R)) bound
  rw [total, sum_const_nat (m := #(space R)) (fun _ _ => rfl)] at h
  have ht : #T = 2^(Fintype.card B - 1) := by
    simp only [T,card_powerset,card_erase_of_mem (mem_univ r),card_univ]
  rw [ht] at h
  have hb : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨r⟩
  have l : 2^(Fintype.card B - 1 + p) ≤ 2^(Fintype.card A) := Nat.pow_le_pow_right (by decide)
    (show Fintype.card B - 1 + p ≤ Fintype.card A by omega)
  rw [pow_add] at l
  exact Nat.le_of_mul_le_mul_left (l.trans h) (Nat.pow_pos (by decide))

omit ends in
private theorem even_word (x : Finset A) (hx : x ∈ space R) (b : B) :
    #(row R x b) % 2 = 0 := by
  have e : syn R x = ∅ := (mem_filter.mp hx).2
  have h : b ∉ syn R x := by simp [e]
  simp only [syn,mem_filter,mem_univ,true_and] at h
  omega

private theorem size_cap (k : ℕ) (cap : (∑ b, #(row R univ b) / 2) < 3 * 2^k)
    (x : Finset A) (hx : x ∈ space R) : #x < 3 * 2^k := by
  have h := sum_mono_nat (s := (univ : Finset B)) (f := fun b => #(row R x b))
    (g := fun b => 2 * (#(row R univ b) / 2)) (by
      intro b _
      dsimp only
      have := even_word R x hx b
      have hle : #(row R x b) ≤ #(row R univ b) :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      omega)
  rw [twice R ends, ← mul_sum] at h
  omega

/-- Extra independent binary choices force a quantitative lower bound
on the number of distinct even edge sets of size p or 2p. -/
theorem incidence_count (r : B) (k d : ℕ)
    (size : 2^k + d + Fintype.card B ≤ Fintype.card A + 1)
    (cap : (∑ b, #(row R univ b) / 2) < 3 * 2^k) :
    2^(d+1) ≤ 1 + #((space R).filter fun x => #x = 2^k ∨ #x = 2^(k+1)) := by
  have zero : ∅ ∈ space R := by simp [space,syn,row]
  have add (x : Finset A) (hx : x ∈ space R) (y : Finset A) (hy : y ∈ space R) :
      x ∆ y ∈ space R := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [syn_add,(mem_filter.mp hx).2,(mem_filter.mp hy).2,symmDiff_eq_empty.mpr rfl]
  have aff : AffineFamily (space R) :=
    fun x hx y hy z hz => add z hz _ (add x hx y hy)
  have bound := multiplicity k d (space R) aff (space_large R ends r size) ⟨∅,zero,by simp⟩
  let Z := (space R).filter (fun x => #x = 2^k ∨ #x = 2^(k+1))
  have sub : (space R).filter (fun x => 2^k ∣ #x) ⊆ insert ∅ Z := by
    intro x hx
    obtain ⟨hx,v,hv⟩ := mem_filter.mp hx
    have short := size_cap R ends k cap x hx
    have hlt : v < 3 := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
      rw [← hv, Nat.mul_comm]
      exact short
    have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases h with rfl | rfl | rfl
    · have h0 : x = ∅ := card_eq_zero.mp (by simpa using hv)
      rw [h0]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hx,Or.inl (by simpa using hv)⟩)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hx,Or.inr (by rwa [pow_succ])⟩)
  have huu : #(insert ∅ Z) ≤ #Z + 1 := card_insert_le _ _
  rw [Nat.add_comm 1]
  exact bound.trans ((card_le_card sub).trans huu)

/-- The cap is the sum of the largest even degrees available at each
vertex, divided by two. No connectivity of the input is needed. -/
theorem incidence (r : B) (k : ℕ)
    (size : 2^k + Fintype.card B ≤ Fintype.card A + 1)
    (cap : (∑ b, #(row R univ b) / 2) < 3 * 2^k) :
    ∃ x : Finset A, (∀ b, #(row R x b) % 2 = 0) ∧ (#x = 2^k ∨ #x = 2^(k+1)) := by
  have bound := incidence_count R ends r k 0 (by simpa using size) cap
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 <
      #((space R).filter fun x => #x = 2^k ∨ #x = 2^(k+1)) by omega)
  exact ⟨x,even_word R x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

#print axioms space_large
#print axioms incidence_count
#print axioms incidence
end
end Erdos64.Packing
