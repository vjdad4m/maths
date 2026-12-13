import Incidence

/-!
# An unconditional dyadic even subgraph in every connected cubic graph

An incidence relation represents the graph. Every edge has two distinct
endpoints, every vertex has three incident edges, and every proper
nonempty set of vertices has an edge crossing its cut. Parallel edges
are allowed. The output need not be connected.
-/

namespace Erdos64.Packing
open Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]

def Joined (R : A → B → Prop) : Prop :=
  ∀ s : Finset B, s.Nonempty → s ≠ univ →
    ∃ a : A, ∃ u ∈ s, ∃ v ∉ s, R a u ∧ R a v

def touched (R : A → B → Prop) (s : Finset B) : Finset A :=
  univ.filter (fun a => ∃ v ∈ s, R a v)

private theorem grow (R : A → B → Prop) (joined : Joined R)
    (cubic : ∀ b, #(row R univ b) = 3)
    (m : ℕ) (hm : m ≤ Fintype.card B) :
    ∃ s : Finset B, #s = m ∧ #(touched R s) ≤ 2*m+1 := by
  induction m with
  | zero => exact ⟨∅,rfl,by simp [touched]⟩
  | succ m ih =>
    obtain ⟨s,hs,small⟩ := ih (by omega)
    have hne : s ≠ univ := by intro e; rw [e,card_univ] at hs; omega
    by_cases h : s.Nonempty
    · obtain ⟨a,u,hu,v,hv,au,av⟩ := joined s h hne
      refine ⟨insert v s,by rw [card_insert_of_not_mem hv,hs],?_⟩
      have e : touched R (insert v s) = touched R s ∪ row R univ v := by
        ext i
        simp [touched,row,or_comm]
      rw [e]
      have hp : 0 < #(touched R s ∩ row R univ v) :=
        card_pos.mpr ⟨a,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,u,hu,au⟩,
          mem_filter.mpr ⟨mem_univ _,av⟩⟩⟩
      have := card_union_add_card_inter (touched R s) (row R univ v)
      rw [cubic] at this
      omega
    · have hpos : 0 < Fintype.card B := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      have e : touched R {v} = row R univ v := by ext; simp [touched,row]
      rw [not_nonempty_iff_eq_empty.mp h,card_empty] at hs
      exact ⟨{v},by simp [← hs],by rw [e,cubic]; omega⟩

private theorem scale (s : ℕ) (hs : 0 < s) : ∃ k : ℕ, 2^k ≤ s ∧ s < 2 * 2^k := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : 0 < s
    · obtain ⟨k,hl,hu⟩ := ih h
      by_cases h' : s + 1 < 2 * 2^k
      · exact ⟨k,by omega,h'⟩
      · exact ⟨k+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩
    · exact ⟨0,by simp,by simp; omega⟩

private theorem count_restricted {X : Type} [Fintype X] (s : Finset X)
    (f : X → Prop) (sub : ∀ x, f x → x ∈ s) :
    #(univ.filter (fun x : ↥s => f x.val)) = #(univ.filter f) := by
  refine card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro x hx
    have h := (mem_filter.mp hx).2
    exact ⟨⟨x,sub x h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

omit [Fintype A] [Fintype B] in
private theorem lift_row (R : A → B → Prop) (T : Finset A) (x : Finset ↥T) (b : B) :
    #(row R (x.image Subtype.val) b) = #(x.filter (fun a => R a.val b)) := by
  symm
  refine card_bij (fun a _ => a.val) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ ha,h⟩
  · intro a _ c _ h
    exact Subtype.ext h
  · intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    exact ⟨c,mem_filter.mpr ⟨hc,h⟩,rfl⟩

/-- A nonempty even subgraph with a power-of-two number of edges.
The degree bound makes its nonempty components cycles. -/
theorem cubic [Nonempty B] (R : A → B → Prop) (ends : ∀ a, #(col R a) = 2)
    (deg : ∀ b, #(row R univ b) = 3) (joined : Joined R) :
    ∃ k : ℕ, ∃ x : Finset A, #x = 2^k ∧
      ∀ b, #(row R x b) = 0 ∨ #(row R x b) = 2 := by
  have total : Fintype.card B * 3 = Fintype.card A * 2 := by
    have e : ∑ b, #(row R univ b) = Fintype.card A * 2 := by
      simp only [row,card_filter]
      rw [sum_comm,sum_const_nat (m := 2),card_univ]
      intro a _
      simpa only [col,card_filter] using ends a
    rwa [sum_const_nat (m := 3) (fun b _ => deg b),card_univ] at e
  have hpos : 0 < Fintype.card B := Fintype.card_pos
  obtain ⟨k,hl,hu⟩ := scale (Fintype.card A - Fintype.card B) (by omega)
  obtain ⟨s,hs,hcut⟩ := grow R joined deg (Fintype.card A - Fintype.card B - 2^k) (by omega)
  let U := univ \ s
  let T := univ \ touched R s
  let F (a : ↥T) (b : ↥U) := R a.val b.val
  have into (a : ↥T) (b : B) (h : R a.val b) : b ∈ U :=
    mem_sdiff.mpr ⟨mem_univ _,fun hb => (mem_sdiff.mp a.property).2
      (mem_filter.mpr ⟨mem_univ _,b,hb,h⟩)⟩
  have hc (a : ↥T) : #(col F a) = 2 :=
    (count_restricted U (R a.val) (into a)).trans (ends a.val)
  have sizeU : Fintype.card ↥U = Fintype.card B - #s := by
    simp [U,card_sdiff (subset_univ s)]
  have sizeT : Fintype.card ↥T = Fintype.card A - #(touched R s) := by
    simp [T,card_sdiff (subset_univ _)]
  have hp : 0 < Fintype.card ↥U := by omega
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hp
  have cap : (∑ b, #(row F univ b) / 2) < 3 * 2^k := by
    have e := sum_mono_nat (s := (univ : Finset ↥U))
      (f := fun b => #(row F univ b) / 2) (g := fun _ => 1) (by
        intro b _
        have h : #(row F univ b) ≤ #(row R univ b.val) := by
          change #(univ.filter fun a : ↥T => R a.val b.val) ≤ _
          rw [← lift_row R T univ b.val]
          exact card_le_card (filter_subset_filter _ (subset_univ _))
        rw [deg] at h
        dsimp only
        omega)
    rw [sum_const_nat (m := 1) (fun _ _ => rfl),card_univ,Nat.mul_one] at e
    exact lt_of_le_of_lt e (by omega)
  obtain ⟨x,even,weight⟩ := incidence F hc r k (by omega) cap
  obtain ⟨j,hj⟩ : ∃ j : ℕ, #x = 2^j := weight.elim (fun h => ⟨k,h⟩) (fun h => ⟨k+1,h⟩)
  refine ⟨j,x.image Subtype.val, (card_image_of_injective x Subtype.val_injective).trans hj,?_⟩
  intro b
  have hle : #(row R (x.image Subtype.val) b) ≤ #(row R univ b) :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  rw [deg,lift_row] at hle
  rw [lift_row]
  by_cases hb : b ∈ U
  · have h : #(x.filter (fun a => R a.val b)) % 2 = 0 := even ⟨b,hb⟩
    omega
  · left
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr (fun a _ ha => hb (into a b ha))

#print axioms cubic
end
end Erdos64.Packing
