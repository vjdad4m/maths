import CubicPacking

/-!
# An even subgraph of dyadic size for arbitrary minimum degree three

The argument uses the original graph even when it is disconnected.
A maximal set of vertices accounts for the cost of deleting whole stars.
The last step can use just part of one more star.
-/

namespace Erdos64.Packing
open Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]
variable (R : A → B → Prop) (ends : ∀ a, #(col R a) = 2)
  (deg : ∀ b, 3 ≤ #(row R univ b))

private def cost (b : B) : ℕ := #(row R univ b) - 2
private def bill (s : Finset B) := ∑ b ∈ s, cost R b

include deg in
private theorem debit (s : Finset B) :
    bill R s + 2 * #s = ∑ a, #((col R a) ∩ s) := by
  have h : (∑ b ∈ s, #(row R univ b)) = bill R s + 2 * #s := by
    unfold bill
    have tw : (∑ _b ∈ s, (2:ℕ)) = #s*2 := sum_const_nat (fun _ _ => rfl)
    rw [mul_comm 2, ← tw, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    unfold cost
    have := deg b
    omega
  rw [← h]
  simp only [row, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have sub : col R a ∩ s = s.filter (R a) := by
    ext x
    simp [col,and_comm]
  rw [sub,card_filter]

/- If there is no crossing edge then each touched edge is counted twice. -/
include ends deg in
private theorem boundary {s : Finset B} (ht : #s + bill R s < #(touched R s)) :
    ∃ b ∉ s, 0 < #(touched R s ∩ row R univ b) := by
  by_contra! h
  have e : (∑ a, #(col R a ∩ s)) = #(touched R s) * 2 := by
    unfold touched
    rw [card_filter, sum_mul]
    apply sum_congr rfl
    intro a _
    split
    · rename_i hit
      have sub : col R a ⊆ s := by
        intro b hb
        by_contra hn
        have ha : a ∈ touched R s := mem_filter.mpr ⟨mem_univ _,hit⟩
        have he : a ∈ row R univ b := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
        have := card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,he⟩⟩
        have := h b hn
        omega
      rw [inter_eq_left.mpr sub,ends,one_mul]
    · rename_i miss
      have hem : col R a ∩ s = ∅ := by
        by_contra hn
        obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr hn
        obtain ⟨ha,hs⟩ := mem_inter.mp hb
        exact miss ⟨b,hs,(mem_filter.mp ha).2⟩
      simp [hem]
  rw [← debit R deg] at e
  omega

include ends deg in
private theorem budget (x : B) (p : ℕ) (cheap : cost R x + Fintype.card B + p ≤ Fintype.card A)
    (hu : Fintype.card A < Fintype.card B + 2*p) :
    ∃ (s : Finset B) (v : B) (r : ℕ), x ∈ s ∧ v ∉ s ∧ r < cost R v ∧
      #(touched R s) ≤ #s + bill R s + 1 ∧
      bill R s + r + Fintype.card B + p = Fintype.card A := by
  let T := (univ : Finset (Finset B)).filter fun s =>
    x ∈ s ∧ bill R s + Fintype.card B + p ≤ Fintype.card A ∧
    #(touched R s) ≤ #s + bill R s + 1
  have start : {x} ∈ T := by
    have e : touched R {x} = row R univ x := by ext a; simp [touched,row]
    refine mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,by simpa [bill] using cheap,?_⟩
    rw [e,card_singleton]
    simp only [bill,sum_singleton,cost]
    omega
  obtain ⟨s,hs,maximal⟩ := exists_max_image T card ⟨_,start⟩
  obtain ⟨hx,hs1,hs2⟩ := (mem_filter.mp hs).2
  have proper : s ≠ univ := by
    rintro rfl
    have e := debit R deg univ
    rw [sum_const_nat (m := 2) (fun a _ => by rw [inter_univ,ends]),card_univ,card_univ] at e
    omega
  obtain ⟨v,hv,he⟩ : ∃ v ∉ s,
      #(touched R (insert v s)) ≤ #(insert v s) + bill R (insert v s) + 1 := by
    obtain ⟨v,hv,cross⟩ : ∃ v ∉ s,
        (#s + bill R s < #(touched R s) → 0 < #(touched R s ∩ row R univ v)) := by
      by_cases h : #s + bill R s < #(touched R s)
      · obtain ⟨v,hv,hv'⟩ := boundary R ends deg h
        exact ⟨v,hv,fun _ => hv'⟩
      · obtain ⟨v,_,hv⟩ := not_subset.mp (show ¬ univ ⊆ s from
          fun h => proper (Subset.antisymm (subset_univ s) h))
        exact ⟨v,hv,fun hx => (h hx).elim⟩
    refine ⟨v,hv,?_⟩
    have add : touched R (insert v s) = touched R s ∪ row R univ v := by
      ext i
      simp [touched,row,or_comm]
    have plus : bill R (insert v s) = cost R v + bill R s := sum_insert hv
    rw [add,plus,card_insert_of_not_mem hv]
    have := card_union_add_card_inter (touched R s) (row R univ v)
    unfold cost
    omega
  let r := Fintype.card A - (bill R s + Fintype.card B + p)
  have pay : bill R s + r + Fintype.card B + p = Fintype.card A := by unfold r; omega
  refine ⟨s,v,r,hx,hv,?_,hs2,pay⟩
  by_contra! affordable
  have plus : bill R (insert v s) = cost R v + bill R s := sum_insert hv
  have low : bill R (insert v s) + Fintype.card B + p ≤ Fintype.card A := by rw [plus]; omega
  have m := maximal (insert v s) (mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem hx,low,he⟩)
  rw [card_insert_of_not_mem hv] at m
  omega

include ends deg in
private theorem choose_cut (x : B) (J : Finset A) (hj : J ⊆ row R univ x)
    (p : ℕ) (hl : Fintype.card B + p ≤ Fintype.card A)
    (hu : Fintype.card A < Fintype.card B + 2*p)
    (hj' : #J + Fintype.card B + p ≤ Fintype.card A + 1) :
    ∃ (s : Finset B) (v : B) (r : ℕ) (K : Finset A),
      v ∉ s ∧ K ⊆ row R univ v ∧ J ⊆ touched R s ∪ K ∧
      #(touched R s ∪ K) ≤ #s + bill R s + r + 1 ∧
      bill R s + r + Fintype.card B + p = Fintype.card A ∧
      r ≤ #K ∧ r < cost R v := by
  by_cases small : cost R x + Fintype.card B + p ≤ Fintype.card A
  · obtain ⟨s,v,r,hx,hv,hr,ht,pay⟩ := budget R ends deg x p small hu
    obtain ⟨K,hK,hcard⟩ := exists_subset_card_eq
      (show r ≤ #(row R univ v) by unfold cost at hr; omega)
    refine ⟨s,v,r,K,hv,hK,?_,?_,pay,hcard.ge,hr⟩
    · intro a ha
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,x,hx,(mem_filter.mp (hj ha)).2⟩)
    · have := card_union_le (touched R s) K
      omega
  · let r := Fintype.card A - (Fintype.card B + p)
    have hr : r < cost R x := by unfold r; omega
    obtain ⟨K,hjK,hK,hcard⟩ := exists_subsuperset_card_eq hj
      (show #J ≤ r+1 by unfold r; omega)
      (show r+1 ≤ #(row R univ x) by unfold cost at hr; omega)
    refine ⟨∅,x,r,K,by simp,hK,hjK.trans subset_union_right,?_,?_,by omega,hr⟩
    · simp [touched,bill,hcard]
    · simp only [bill,sum_empty,zero_add]
      unfold r
      omega

omit [Fintype A] [Fintype B] in
private theorem lift_row (T : Finset A) (y : Finset ↥T) (b : B) :
    #(row R (y.image Subtype.val) b) = #(y.filter (fun a => R a.val b)) := by
  rw [row,filter_image,card_image_of_injective _ Subtype.val_injective]

include ends deg in
theorem star_packing (x : B) (J : Finset A) (hj : J ⊆ row R univ x)
    (k : ℕ) (hl : Fintype.card B + 2^k ≤ Fintype.card A)
    (hu : Fintype.card A < Fintype.card B + 2*2^k)
    (hj' : #J + Fintype.card B + 2^k ≤ Fintype.card A + 1) :
    ∃ y : Finset A, Disjoint y J ∧ (∀ b, #(row R y b) % 2 = 0) ∧
      (#y = 2^k ∨ #y = 2^(k+1)) := by
  obtain ⟨s,v,r,K,hv,hK,havoid,ht,pay,hr,hc⟩ :=
    choose_cut R ends deg x J hj (2^k) hl hu hj'
  let U := univ \ s
  let T := univ \ (touched R s ∪ K)
  let F (a : ↥T) (b : ↥U) := R a.val b.val
  have into (a : ↥T) (b : B) (h : R a.val b) : b ∈ U :=
    mem_sdiff.mpr ⟨mem_univ _,fun hb => (mem_sdiff.mp a.property).2
      (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,b,hb,h⟩))⟩
  have cols (a : ↥T) : #(col F a) = 2 := by
    have eq : U.filter (R a.val) = col R a.val := by
      ext b
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨into a b (mem_filter.mp h).2,(mem_filter.mp h).2⟩⟩
    have he := ends a.val
    rw [← eq,card_filter,sum_subtype U (fun _ => Iff.rfl)] at he
    simpa only [col,card_filter,F] using he
  have sizeU : Fintype.card ↥U = Fintype.card B - #s := by
    simp [U,card_sdiff (subset_univ s)]
  have sizeT : Fintype.card ↥T = Fintype.card A - #(touched R s ∪ K) := by
    rw [Fintype.card_coe,card_sdiff (subset_univ _),card_univ]
  have hvU : v ∈ U := mem_sdiff.mpr ⟨mem_univ _,hv⟩
  have cap : (∑ b, #(row F univ b) / 2) < 3 * 2^k := by
    let z : ↥U := ⟨v,hvU⟩
    have bound := sum_mono_nat (s := (univ : Finset ↥U))
      (f := fun b => #(row F univ b) / 2 + if b = z then r else 0)
      (g := fun b => cost R b.val) (by
        intro b _
        change #(univ.filter fun a : ↥T => R a.val b.val) / 2 +
          (if b = z then r else 0) ≤ _
        rw [← lift_row R T univ b.val]
        have sub := filter_subset_filter (fun a => R a b.val)
          (subset_univ (univ.image (Subtype.val : ↥T → A)))
        change row R _ b.val ⊆ row R univ b.val at sub
        split
        · rename_i eq
          subst b
          have dis : Disjoint (row R (univ.image (Subtype.val : ↥T → A)) v) K := by
            refine disjoint_left.mpr ?_
            intro a ha hk
            obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
            exact (mem_sdiff.mp u.property).2 (mem_union_right _ hk)
          have size := card_le_card (union_subset sub hK)
          rw [card_union_of_disjoint dis] at size
          simp only [z,cost] at size ⊢
          unfold cost at hc
          omega
        · have := card_le_card sub
          have := deg b.val
          simp only [cost]
          omega)
    have splitbill : (∑ b : ↥U, cost R b.val) + bill R s = bill R univ := by
      rw [← sum_subtype U (fun _ => Iff.rfl) (cost R)]
      exact sum_sdiff (subset_univ s)
    have total := debit R deg univ
    rw [sum_const_nat (m := 2) (fun a _ => by rw [inter_univ,ends]),card_univ,card_univ] at total
    rw [sum_add_distrib] at bound
    simp only [sum_ite_eq',mem_univ,if_true] at bound
    omega
  have hsle := card_le_univ s
  obtain ⟨y,even,weight⟩ := incidence F cols ⟨v,hvU⟩ k (by omega) cap
  refine ⟨y.image Subtype.val,?_,?_,?_⟩
  · refine disjoint_left.mpr ?_
    intro a ha hJ
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact (mem_sdiff.mp u.property).2 (havoid hJ)
  · intro b
    rw [lift_row]
    by_cases hb : b ∈ U
    · exact even ⟨b,hb⟩
    · rw [filter_eq_empty_iff.mpr (fun a _ ha => hb (into a b ha))]
      rfl
  · rwa [card_image_of_injective _ Subtype.val_injective]

#print axioms star_packing
end
end Erdos64.Packing
