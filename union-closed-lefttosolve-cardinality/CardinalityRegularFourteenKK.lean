import CardinalityRankDensity
import CardinalityRegularFourteenCertificate

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def edge5Pair (i : Fin 10) : Fin 5 × Fin 5 :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)].getD i.val (0,0)

private def edge5Set (i : Fin 10) : Finset (Fin 5) :=
  {(edge5Pair i).1, (edge5Pair i).2}

private def tri5Edges : List (Nat × Nat × Nat) :=
  [(0,1,4),(0,2,5),(0,3,6),(1,2,7),(1,3,8),(2,3,9),(4,5,7),(4,6,8),(5,6,9),(7,8,9)]

private def pop10 (m : ℕ) : ℕ :=
  (List.range 10).countP (fun i => m.testBit i)

private def triCountMask5 (m : ℕ) : ℕ :=
  tri5Edges.countP (fun t => m.testBit t.1 && m.testBit t.2.1 && m.testBit t.2.2)

private theorem fin5_mask_tri_bound :
    ∀ m ∈ range 1024,
      (pop10 m = 9 → triCountMask5 m ≤ 7) ∧
      (pop10 m = 8 → triCountMask5 m ≤ 5) ∧
      (pop10 m = 7 → triCountMask5 m ≤ 4) ∧
      (pop10 m = 6 → triCountMask5 m ≤ 4) := by decide

private theorem edge5Set_full :
    (univ : Finset (Fin 10)).image edge5Set = (univ : Finset (Fin 5)).powersetCard 2 := by decide

private theorem fin5_tri_decode_eq :
    ∀ m ∈ range 1024,
      let E := (decodeSubset 10 m).image edge5Set
      pop10 m = E.card ∧
      triCountMask5 m =
        (((univ : Finset (Fin 5)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E)).card := by
  decide

private theorem fin5_edges_tri_bound (E : Finset (Finset (Fin 5)))
    (hE : E ⊆ (univ : Finset (Fin 5)).powersetCard 2) :
    (E.card = 9 → (((univ : Finset (Fin 5)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E)).card ≤ 7) ∧
    (E.card = 8 → (((univ : Finset (Fin 5)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E)).card ≤ 5) ∧
    (E.card = 7 → (((univ : Finset (Fin 5)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E)).card ≤ 4) ∧
    (E.card = 6 → (((univ : Finset (Fin 5)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E)).card ≤ 4) := by
  classical
  let W := (univ : Finset (Fin 10)).filter (fun i => edge5Set i ∈ E)
  have hWE : W.image edge5Set = E := by
    ext e
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro he
      have hmem : e ∈ (univ : Finset (Fin 10)).image edge5Set := edge5Set_full ▸ hE he
      obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  have hcov : W ∈ (range (2 ^ 10)).image (decodeSubset 10) := by
    rw [decodeSubset_covers]
    exact mem_powerset.mpr (subset_univ _)
  obtain ⟨m, hm, hdec⟩ := mem_image.mp hcov
  have hm' : m ∈ range 1024 := by simpa using hm
  have hEq : (decodeSubset 10 m).image edge5Set = E := by rw [hdec, hWE]
  obtain ⟨hc, ht⟩ := fin5_tri_decode_eq m hm'
  rw [hEq] at hc ht
  obtain ⟨b9, b8, b7, b6⟩ := fin5_mask_tri_bound m hm'
  rw [hc, ht] at b9 b8 b7 b6
  exact ⟨b9, b8, b7, b6⟩

/-- Any 9-edge graph on 6 vertices contains at most 7 triangles. -/
theorem fin6_nine_edges_max_seven_triangles (E : Finset (Finset (Fin 6)))
    (hE : E ⊆ (univ : Finset (Fin 6)).powersetCard 2) (hcard : E.card = 9) :
    (((univ : Finset (Fin 6)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E)).card ≤ 7 := by
  classical
  let deg (v : Fin 6) : ℕ := (E.filter (fun e => v ∈ e)).card
  have hsum : ∑ v : Fin 6, deg v = 18 := by
    have h1 : ∑ v : Fin 6, deg v = ∑ e ∈ E, e.card := by
      unfold deg
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      have : (univ : Finset (Fin 6)).filter (fun v => v ∈ e) = e := by ext x; simp
      rw [this, sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ e ∈ E, e.card = ∑ _e ∈ E, 2 :=
      sum_congr rfl (fun e he => (mem_powersetCard.mp (hE he)).2)
    rw [h1, h2, sum_const, nsmul_eq_mul, hcard]; norm_num
  have hmin : ∃ v : Fin 6, deg v ≤ 3 := by
    by_contra! hall
    have h24 : 24 ≤ ∑ v : Fin 6, deg v := by
      have : ∑ _v : Fin 6, 4 ≤ ∑ v : Fin 6, deg v := sum_le_sum (fun v _ => hall v)
      simpa using this
    omega
  obtain ⟨v, hv⟩ := hmin
  let Tris := ((univ : Finset (Fin 6)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E)
  let T_in := Tris.filter (fun T => v ∈ T)
  let T_out := Tris.filter (fun T => v ∉ T)
  have hsplit : Tris.card = T_in.card + T_out.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext T; simp only [T_in, T_out, mem_union, mem_filter]; tauto
    · exact disjoint_left.mpr (fun T h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2)
  let Nv := (univ : Finset (Fin 6)).filter (fun u => {v, u} ∈ E)
  have hNv_card : Nv.card = deg v := by
    have hbij : Nv.image (fun u => ({v, u} : Finset (Fin 6))) = E.filter (fun e => v ∈ e) := by
      ext e
      simp only [Nv, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨hu, by simp⟩
      · rintro ⟨heE, hve⟩
        have he2 : e.card = 2 := (mem_powersetCard.mp (hE heE)).2
        have h1 : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, he2]
        obtain ⟨u, hu⟩ := card_eq_one.mp h1
        have heq : e = {v, u} := by rw [← insert_erase hve, hu]
        exact ⟨u, heq ▸ heE, heq.symm⟩
    have hinj : Set.InjOn (fun u => ({v, u} : Finset (Fin 6))) (Nv : Set (Fin 6)) := by
      intro u1 hu1 u2 hu2 h
      dsimp only at h
      have hv1 : u1 ≠ v := by
        intro heq; subst heq
        have heE : ({u1, u1} : Finset (Fin 6)) ∈ E := (mem_filter.mp hu1).2
        have hc := (mem_powersetCard.mp (hE heE)).2
        simp at hc
      have hmem : u1 ∈ ({v, u2} : Finset (Fin 6)) := by
        rw [← h]; simp
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact absurd rfl hv1
      · rfl
    rw [← card_image_of_injOn hinj, hbij]
  have hTin : T_in.card ≤ (deg v).choose 2 := by
    have hsub : T_in.image (·.erase v) ⊆ Nv.powersetCard 2 := by
      intro P hP
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hP
      obtain ⟨hTris, hvT⟩ := mem_filter.mp hT
      obtain ⟨hT3, hTE⟩ := mem_filter.mp hTris
      rw [mem_powersetCard]
      refine ⟨?_, by rw [card_erase_of_mem hvT, (mem_powersetCard.mp hT3).2]⟩
      intro u hu
      have huv : u ≠ v := (mem_erase.mp hu).1
      have huT : u ∈ T := (mem_erase.mp hu).2
      refine mem_filter.mpr ⟨mem_univ _, hTE (mem_powersetCard.mpr ⟨?_, card_pair huv.symm⟩)⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hinj : Set.InjOn (·.erase v) (T_in : Set (Finset (Fin 6))) := by
      intro T1 h1 T2 h2 h
      dsimp only at h
      rw [← insert_erase (mem_filter.mp h1).2, ← insert_erase (mem_filter.mp h2).2, h]
    calc T_in.card = (T_in.image (·.erase v)).card := (card_image_of_injOn hinj).symm
      _ ≤ (Nv.powersetCard 2).card := card_le_card hsub
      _ = (deg v).choose 2 := by rw [card_powersetCard, hNv_card]
  let e5 : ↥((univ : Finset (Fin 6)).erase v) ≃ Fin 5 :=
    Fintype.equivOfCardEq (by simp)
  let phi (A : Finset (Fin 6)) : Finset (Fin 5) :=
    (univ : Finset (Fin 5)).filter (fun i => (e5.symm i).val ∈ A)
  have phi_card (A : Finset (Fin 6)) (hvA : v ∉ A) : (phi A).card = A.card := by
    have hsub : A ⊆ univ.erase v := fun x hx => mem_erase.mpr ⟨fun h => hvA (h ▸ hx), mem_univ _⟩
    have hbij : (phi A).image (fun i => (e5.symm i).val) = A := by
      ext x
      simp only [phi, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        exact ⟨e5 ⟨x, hsub hx⟩, by simpa using hx, by simp⟩
    have hinj : Function.Injective (fun i : Fin 5 => (e5.symm i).val) :=
      fun i j h => e5.symm.injective (Subtype.ext h)
    calc (phi A).card = ((phi A).image (fun i => (e5.symm i).val)).card :=
          (card_image_of_injective _ hinj).symm
      _ = A.card := congrArg Finset.card hbij
  have phi_inj : Set.InjOn phi {A : Finset (Fin 6) | v ∉ A} := by
    intro A hA B hB heq
    ext x
    by_cases hxv : x = v
    · subst hxv
      have h1 : x ∉ A := hA
      have h2 : x ∉ B := hB
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · have hmem := Finset.ext_iff.mp heq (e5 ⟨x, mem_erase.mpr ⟨hxv, mem_univ _⟩⟩)
      simpa [phi] using hmem
  let E_out := E.filter (fun e => v ∉ e)
  let E5 := E_out.image phi
  have hEout_card : E_out.card = 9 - deg v := by
    have hadd : deg v + E_out.card = E.card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext e; simp only [E_out, mem_union, mem_filter]; tauto
      · exact disjoint_left.mpr (fun e h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2)
    omega
  have hE5_card : E5.card = 9 - deg v := by
    have hinj : Set.InjOn phi (E_out : Set (Finset (Fin 6))) :=
      phi_inj.mono (fun e he => (mem_filter.mp he).2)
    unfold E5; rw [card_image_of_injOn hinj, hEout_card]
  have hE5_sub : E5 ⊆ (univ : Finset (Fin 5)).powersetCard 2 := by
    intro e5' he5'
    obtain ⟨e, he, rfl⟩ := mem_image.mp he5'
    obtain ⟨heE, hve⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [phi_card e hve, (mem_powersetCard.mp (hE heE)).2]⟩
  have hTout_sub : T_out.image phi ⊆ ((univ : Finset (Fin 5)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E5) := by
    intro T5 hT5
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hT5
    obtain ⟨hTris, hvT⟩ := mem_filter.mp hT
    obtain ⟨hT3, hTE⟩ := mem_filter.mp hTris
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [phi_card T hvT, (mem_powersetCard.mp hT3).2]⟩, ?_⟩
    intro e5' he5'
    obtain ⟨he5sub, he5card⟩ := mem_powersetCard.mp he5'
    let e := e5'.image (fun i => (e5.symm i).val)
    have hinj : Function.Injective (fun i : Fin 5 => (e5.symm i).val) :=
      fun i j h => e5.symm.injective (Subtype.ext h)
    have heT : e ⊆ T := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp (he5sub hi)).2
    have hve : v ∉ e := fun h => hvT (heT h)
    have he2 : e.card = 2 := by rw [card_image_of_injective _ hinj, he5card]
    have heE : e ∈ E := hTE (mem_powersetCard.mpr ⟨heT, he2⟩)
    have hphie : phi e = e5' := by
      ext i
      simp only [phi, e, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨j, hj, hji⟩
        have := hinj hji; subst this; exact hj
      · intro hi; exact ⟨i, hi, rfl⟩
    exact hphie ▸ mem_image.mpr ⟨e, mem_filter.mpr ⟨heE, hve⟩, rfl⟩
  have hTout_le : T_out.card ≤ (((univ : Finset (Fin 5)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E5)).card := by
    have hinj : Set.InjOn phi (T_out : Set (Finset (Fin 6))) :=
      phi_inj.mono (fun T hT => (mem_filter.mp hT).2)
    rw [← card_image_of_injOn hinj]
    exact card_le_card hTout_sub
  obtain ⟨b9, b8, b7, b6⟩ := fin5_edges_tri_bound E5 hE5_sub
  change Tris.card ≤ 7
  have hcases : deg v = 0 ∨ deg v = 1 ∨ deg v = 2 ∨ deg v = 3 := by omega
  rcases hcases with hd | hd | hd | hd
  · have hE9 : E5.card = 9 := by rw [hE5_card, hd]
    have h1 := b9 hE9
    have h0 : (0 : ℕ).choose 2 = 0 := by decide
    rw [hd, h0] at hTin; omega
  · have hE8 : E5.card = 8 := by rw [hE5_card, hd]
    have h1 := b8 hE8
    have h0 : (1 : ℕ).choose 2 = 0 := by decide
    rw [hd, h0] at hTin; omega
  · have hE7 : E5.card = 7 := by rw [hE5_card, hd]
    have h1 := b7 hE7
    have h0 : (2 : ℕ).choose 2 = 1 := by decide
    rw [hd, h0] at hTin; omega
  · have hE6 : E5.card = 6 := by rw [hE5_card, hd]
    have h1 := b6 hE6
    have h0 : (3 : ℕ).choose 2 = 3 := by decide
    rw [hd, h0] at hTin; omega

/-- Kruskal-Katona on Fin 6: any 8 three-subsets have upper shadow of size at least 10 in rank 4. -/
theorem fin6_eight_triples_upper_shadow (H : Finset (Finset (Fin 6)))
    (hH : H ⊆ (univ : Finset (Fin 6)).powersetCard 3) (hcard : H.card = 8) :
    10 ≤ (((univ : Finset (Fin 6)).powersetCard 4).filter (fun F => ∃ T ∈ H, T ⊆ F)).card := by
  classical
  let U := ((univ : Finset (Fin 6)).powersetCard 4).filter (fun F => ∃ T ∈ H, T ⊆ F)
  change 10 ≤ U.card
  by_contra! hlt
  have hUle : U.card ≤ 9 := by omega
  let comp (A : Finset (Fin 6)) : Finset (Fin 6) := univ \ A
  have comp_inv (A : Finset (Fin 6)) : comp (comp A) = A := Finset.sdiff_sdiff_eq_self (subset_univ A)
  have comp_inj : Function.Injective comp := fun A B h => by rw [← comp_inv A, ← comp_inv B, h]
  have comp_card (A : Finset (Fin 6)) : (comp A).card = 6 - A.card := by
    have hadd := card_sdiff_add_card_eq_card (subset_univ A)
    have h6 : (univ : Finset (Fin 6)).card = 6 := by decide
    change (comp A).card + A.card = (univ : Finset (Fin 6)).card at hadd
    omega
  let E0 := U.image comp
  have hE0_sub : E0 ⊆ (univ : Finset (Fin 6)).powersetCard 2 := by
    intro e he
    obtain ⟨F, hF, rfl⟩ := mem_image.mp he
    have hF4 := (mem_powersetCard.mp (mem_filter.mp hF).1).2
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [comp_card F, hF4]
  have hE0_card : E0.card ≤ 9 := by rw [card_image_of_injective _ comp_inj]; exact hUle
  have hrem_card : 9 - E0.card ≤ ((univ : Finset (Fin 6)).powersetCard 2 \ E0).card := by
    have h15 : ((univ : Finset (Fin 6)).powersetCard 2).card = 15 := by decide
    have hadd := card_sdiff_add_card_eq_card hE0_sub
    omega
  obtain ⟨Extra, hExtra_sub, hExtra_card⟩ := exists_subset_card_eq hrem_card
  let E := E0 ∪ Extra
  have hDisj : Disjoint E0 Extra :=
    disjoint_left.mpr (fun e h1 h2 => (mem_sdiff.mp (hExtra_sub h2)).2 h1)
  have hE_sub : E ⊆ (univ : Finset (Fin 6)).powersetCard 2 :=
    union_subset hE0_sub (hExtra_sub.trans sdiff_subset)
  have hE_card : E.card = 9 := by
    rw [card_union_of_disjoint hDisj, hExtra_card]; omega
  have hHcomp_sub : H.image comp ⊆ ((univ : Finset (Fin 6)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E) := by
    intro T' hT'
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
    have hT3 := (mem_powersetCard.mp (hH hT)).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [comp_card T, hT3]⟩, ?_⟩
    intro e he
    obtain ⟨heT', he2⟩ := mem_powersetCard.mp he
    have hF4 : (comp e).card = 4 := by rw [comp_card e, he2]
    have hTF : T ⊆ comp e := by
      intro x hx
      refine mem_sdiff.mpr ⟨mem_univ _, fun hxe => ?_⟩
      exact (mem_sdiff.mp (heT' hxe)).2 hx
    have hFU : comp e ∈ U :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hF4⟩, ⟨T, hT, hTF⟩⟩
    have heE0 : e ∈ E0 := by
      rw [← comp_inv e]
      exact mem_image_of_mem comp hFU
    exact mem_union_left Extra heE0
  have h8 : 8 ≤ (((univ : Finset (Fin 6)).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ E)).card := by
    calc 8 = H.card := hcard.symm
      _ = (H.image comp).card := (card_image_of_injective _ comp_inj).symm
      _ ≤ _ := card_le_card hHcomp_sub
  have h7 := fin6_nine_edges_max_seven_triangles E hE_sub hE_card
  omega

/-- Algebraic proof of the c0 = 1, c1 = 6 case for regular 14-on-7. -/
theorem reg14_c0_1_k6_law
    (J : Finset (Finset (Fin 7)))
    (hJcl : ∀ A ∈ J, ∀ B ∈ J, A ∪ B ∈ J)
    (hEmpty : (∅ : Finset (Fin 7)) ∈ J)
    (hSingIn : ∀ i : Fin 7, i.val < 6 → ({i} : Finset (Fin 7)) ∈ J)
    (hSingOut : ({(6 : Fin 7)} : Finset (Fin 7)) ∉ J)
    (hTop6 : ∀ B : Finset (Fin 7), 6 ≤ B.card → B ∈ J)
    (hFour6 : 8 ≤ (J.filter (fun A => A.card = 4 ∧ (6 : Fin 7) ∈ A)).card) :
    (0 ≤ ∑ A ∈ J, maskWeightedIntrinsic (fun _ => 1) A) ∧
    (0 ≤ ∑ A ∈ J, maskWeightedOrdinary (fun _ => 1) A) := by
  classical
  let W : Finset (Fin 7) := univ.erase 6
  have hW_sub : ∀ A : Finset (Fin 7), A ⊆ W → A ∈ J := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro _; exact hEmpty
    | insert x S _ ih =>
      intro hsub
      have hxW : x ∈ W := hsub (mem_insert_self _ _)
      have hxlt : x.val < 6 := by
        have hne : x ≠ 6 := (mem_erase.mp hxW).1
        have := x.isLt; omega
      have hS : S ∈ J := ih (fun y hy => hsub (mem_insert_of_mem hy))
      have hxJ : ({x} : Finset (Fin 7)) ∈ J := hSingIn x hxlt
      have heq : insert x S = {x} ∪ S := by ext z; simp
      rw [heq]; exact hJcl _ hxJ _ hS
  let J_out := J.filter (fun A => (6 : Fin 7) ∉ A)
  let J_in := J.filter (fun A => (6 : Fin 7) ∈ A)
  have hJ_split (f : Finset (Fin 7) → ℤ) :
      (∑ A ∈ J, f A) = (∑ A ∈ J_out, f A) + (∑ A ∈ J_in, f A) := by
    rw [← sum_union]
    · congr 1; ext A; simp only [J_out, J_in, mem_union, mem_filter]; tauto
    · exact disjoint_left.mpr (fun A h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2)
  have hJ_out_eq : J_out = W.powerset := by
    ext A
    simp only [J_out, W, mem_filter, mem_powerset]
    constructor
    · rintro ⟨_, h6⟩ x hx; exact mem_erase.mpr ⟨fun h => h6 (h ▸ hx), mem_univ _⟩
    · intro hsub
      exact ⟨hW_sub A hsub, fun h6 => (mem_erase.mp (hsub h6)).1 rfl⟩
  have hOut_int : (∑ A ∈ J_out, maskWeightedIntrinsic (fun _ => 1) A) = -256 := by
    rw [hJ_out_eq]; decide
  have hOut_ord : (∑ A ∈ J_out, maskWeightedOrdinary (fun _ => 1) A) = -64 := by
    rw [hJ_out_eq]; decide
  let U := J_in.image (·.erase 6)
  have hU_sub : U ⊆ W.powerset := by
    intro B hB
    obtain ⟨A, _, rfl⟩ := mem_image.mp hB
    exact mem_powerset.mpr (fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩)
  have hU_up : ∀ B ∈ U, ∀ C ∈ W.powerset, B ⊆ C → C ∈ U := by
    intro B hB C hC hBC
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    obtain ⟨hAJ, h6A⟩ := mem_filter.mp hA
    have hCJ : C ∈ J := hW_sub C (mem_powerset.mp hC)
    have hU_mem : A ∪ C ∈ J := hJcl A hAJ C hCJ
    have h6AC : (6 : Fin 7) ∈ A ∪ C := mem_union_left C h6A
    have heq : (A ∪ C).erase 6 = C := by
      ext x
      simp only [mem_erase, mem_union]
      constructor
      · rintro ⟨hx6, hxA | hxC⟩
        · exact hBC (mem_erase.mpr ⟨hx6, hxA⟩)
        · exact hxC
      · intro hxC
        exact ⟨(mem_erase.mp (mem_powerset.mp hC hxC)).1, Or.inr hxC⟩
    exact heq ▸ mem_image.mpr ⟨A ∪ C, mem_filter.mpr ⟨hU_mem, h6AC⟩, rfl⟩
  have hU_no0 : (∅ : Finset (Fin 7)) ∉ U := by
    intro h0
    obtain ⟨A, hA, hAe⟩ := mem_image.mp h0
    obtain ⟨hAJ, h6A⟩ := mem_filter.mp hA
    have : A = {6} := by rw [← insert_erase h6A, hAe]; rfl
    exact hSingOut (this ▸ hAJ)
  have hIn_sum (f : Finset (Fin 7) → ℤ) :
      (∑ A ∈ J_in, f A) = ∑ B ∈ U, f (insert 6 B) := by
    have hinj : Set.InjOn (·.erase 6) (J_in : Set (Finset (Fin 7))) := by
      intro A1 h1 A2 h2 h
      dsimp only at h
      rw [← insert_erase (mem_filter.mp h1).2, ← insert_erase (mem_filter.mp h2).2, h]
    rw [sum_image hinj]
    apply sum_congr rfl
    intro A hA
    rw [insert_erase (mem_filter.mp hA).2]
  have hScore_int (B : Finset (Fin 7)) (hBW : B ⊆ W) :
      maskWeightedIntrinsic (fun _ => 1) (insert 6 B) =
        2 * ((B.card : ℤ) + 1) * ((B.card : ℤ) + 1) - 6 * ((B.card : ℤ) + 1) - 7 := by
    have h6B : (6 : Fin 7) ∉ B := fun h => (mem_erase.mp (hBW h)).1 rfl
    have hc : (insert 6 B).card = B.card + 1 := card_insert_of_notMem h6B
    unfold maskWeightedIntrinsic contribution
    simp only [Nat.cast_one, one_mul]
    have hsum1 : (∑ i : Fin 7, if i ∈ insert 6 B then ((insert 6 B).card : ℤ) else -((insert 6 B).card : ℤ) - 1) =
        ((insert 6 B).card : ℤ) * ((insert 6 B).card : ℤ) -
        (7 - ((insert 6 B).card : ℤ)) * (((insert 6 B).card : ℤ) + 1) := by
      have hp : ∑ i : Fin 7, (if i ∈ insert 6 B then ((insert 6 B).card : ℤ) else 0) =
          ((insert 6 B).card : ℤ) * ((insert 6 B).card : ℤ) := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      have hn : ∑ i : Fin 7, (if i ∉ insert 6 B then ((insert 6 B).card : ℤ) + 1 else 0) =
          (7 - ((insert 6 B).card : ℤ)) * (((insert 6 B).card : ℤ) + 1) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hcomp : ((univ : Finset (Fin 7)).filter (fun i => i ∉ insert 6 B)).card + (insert 6 B).card = 7 := by
          have : (univ : Finset (Fin 7)).filter (fun i => i ∉ insert 6 B) = univ \ insert 6 B := by
            ext x; simp
          rw [this]
          have hadd := card_sdiff_add_card_eq_card (subset_univ (insert 6 B))
          have h7 : (univ : Finset (Fin 7)).card = 7 := by decide
          omega
        have hcast : (((univ : Finset (Fin 7)).filter (fun i => i ∉ insert 6 B)).card : ℤ) =
            7 - ((insert 6 B).card : ℤ) := by omega
        rw [hcast]
      have hsp : (∑ i : Fin 7, if i ∈ insert 6 B then ((insert 6 B).card : ℤ) else -((insert 6 B).card : ℤ) - 1) =
          (∑ i : Fin 7, if i ∈ insert 6 B then ((insert 6 B).card : ℤ) else 0) -
          (∑ i : Fin 7, if i ∉ insert 6 B then ((insert 6 B).card : ℤ) + 1 else 0) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl; intro i _
        by_cases hi : i ∈ insert 6 B <;> simp [hi]; ring
      rw [hsp, hp, hn]
    rw [hsum1, hc]; push_cast; ring
  have hScore_ord (B : Finset (Fin 7)) (hBW : B ⊆ W) :
      maskWeightedOrdinary (fun _ => 1) (insert 6 B) = 2 * ((B.card : ℤ) + 1) - 7 := by
    have h6B : (6 : Fin 7) ∉ B := fun h => (mem_erase.mp (hBW h)).1 rfl
    have hc : (insert 6 B).card = B.card + 1 := card_insert_of_notMem h6B
    unfold maskWeightedOrdinary
    simp only [Nat.cast_one, one_mul]
    have hp : ∑ i : Fin 7, (if i ∈ insert 6 B then (1 : ℤ) else 0) = ((insert 6 B).card : ℤ) := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    have hsp : (∑ i : Fin 7, if i ∈ insert 6 B then (1 : ℤ) else -1) =
        2 * (∑ i : Fin 7, if i ∈ insert 6 B then (1 : ℤ) else 0) - 7 := by
      have h7 : (∑ _i : Fin 7, (1 : ℤ)) = 7 := by decide
      rw [mul_sum, ← h7, ← sum_sub_distrib]
      apply sum_congr rfl; intro i _
      by_cases hi : i ∈ insert 6 B <;> simp [hi]
    rw [hsp, hp, hc]; push_cast; ring
  by_cases hU1 : ∃ y ∈ W, ({y} : Finset (Fin 7)) ∈ U
  · obtain ⟨y, hyW, hyU⟩ := hU1
    let U_y := U.filter (fun B => y ∈ B)
    let U_ny := U.filter (fun B => y ∉ B)
    have hU_split (f : Finset (Fin 7) → ℤ) :
        (∑ B ∈ U, f B) = (∑ B ∈ U_y, f B) + (∑ B ∈ U_ny, f B) := by
      rw [← sum_union]
      · congr 1; ext B; simp only [U_y, U_ny, mem_union, mem_filter]; tauto
      · exact disjoint_left.mpr (fun B h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2)
    have hUy_eq : U_y = W.powerset.filter (fun B => y ∈ B) := by
      ext B
      simp only [U_y, mem_filter]
      constructor
      · rintro ⟨hBU, hyB⟩; exact ⟨hU_sub hBU, hyB⟩
      · rintro ⟨hBW, hyB⟩
        exact ⟨hU_up {y} hyU B hBW (singleton_subset_iff.mpr hyB), hyB⟩
    let W' := W.erase y
    have hW'_card : W'.card = 5 := by
      have hW6 : W.card = 6 := by decide
      rw [card_erase_of_mem hyW, hW6]
    have hUy_map : U_y = W'.powerset.image (insert y) := by
      rw [hUy_eq]
      ext B
      simp only [mem_filter, mem_powerset, mem_image, W']
      constructor
      · rintro ⟨hBW, hyB⟩
        exact ⟨B.erase y, fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, hBW (mem_erase.mp hx).2⟩, insert_erase hyB⟩
      · rintro ⟨C, hCW', rfl⟩
        exact ⟨insert_subset hyW (hCW'.trans (erase_subset _ _)), mem_insert_self _ _⟩
    have hUy_inj : Set.InjOn (insert y) (W'.powerset : Set (Finset (Fin 7))) := by
      intro C1 h1 C2 h2 heq
      have hy1 : y ∉ C1 := fun h => (mem_erase.mp (mem_powerset.mp h1 h)).1 rfl
      have hy2 : y ∉ C2 := fun h => (mem_erase.mp (mem_powerset.mp h2 h)).1 rfl
      have := congrArg (·.erase y) heq
      rwa [erase_insert hy1, erase_insert hy2] at this
    have hUy_ord : (∑ B ∈ U_y, maskWeightedOrdinary (fun _ => 1) (insert 6 B)) = 64 := by
      rw [hUy_map, sum_image hUy_inj]
      have h1 : ∀ C ∈ W'.powerset, maskWeightedOrdinary (fun _ => 1) (insert 6 (insert y C)) =
          2 * (C.card : ℤ) - 3 := by
        intro C hC
        have hyC : y ∉ C := fun h => (mem_erase.mp (mem_powerset.mp hC h)).1 rfl
        rw [hScore_ord (insert y C) (insert_subset hyW ((mem_powerset.mp hC).trans (erase_subset _ _))),
            card_insert_of_notMem hyC]; push_cast; ring
      rw [sum_congr rfl h1]
      have hto : ∀ C ∈ W'.powerset, C.card ∈ range 6 := fun C hC =>
        mem_range.mpr (by have := card_le_card (mem_powerset.mp hC); omega)
      rw [← sum_fiberwise_of_maps_to hto (fun C => 2 * (C.card : ℤ) - 3)]
      have hfib (r : ℕ) (_ : r ∈ range 6) :
          (∑ C ∈ W'.powerset.filter (fun C => C.card = r), (2 * (C.card : ℤ) - 3)) =
            ((5 : ℕ).choose r : ℤ) * (2 * (r : ℤ) - 3) := by
        have eq1 : W'.powerset.filter (fun C => C.card = r) = W'.powersetCard r := by
          ext C; simp [mem_powersetCard]
        rw [sum_congr rfl (fun C hC => by rw [(mem_filter.mp hC).2]), sum_const, nsmul_eq_mul, eq1,
            card_powersetCard, hW'_card]
      rw [sum_congr rfl hfib]; decide
    have hUy_int : (∑ B ∈ U_y, maskWeightedIntrinsic (fun _ => 1) (insert 6 B)) = 288 := by
      rw [hUy_map, sum_image hUy_inj]
      have h1 : ∀ C ∈ W'.powerset, maskWeightedIntrinsic (fun _ => 1) (insert 6 (insert y C)) =
          2 * ((C.card : ℤ) + 2) * ((C.card : ℤ) + 2) - 6 * ((C.card : ℤ) + 2) - 7 := by
        intro C hC
        have hyC : y ∉ C := fun h => (mem_erase.mp (mem_powerset.mp hC h)).1 rfl
        rw [hScore_int (insert y C) (insert_subset hyW ((mem_powerset.mp hC).trans (erase_subset _ _))),
            card_insert_of_notMem hyC]; push_cast; ring
      rw [sum_congr rfl h1]
      have hto : ∀ C ∈ W'.powerset, C.card ∈ range 6 := fun C hC =>
        mem_range.mpr (by have := card_le_card (mem_powerset.mp hC); omega)
      rw [← sum_fiberwise_of_maps_to hto (fun C => 2 * ((C.card : ℤ) + 2) * ((C.card : ℤ) + 2) - 6 * ((C.card : ℤ) + 2) - 7)]
      have hfib (r : ℕ) (_ : r ∈ range 6) :
          (∑ C ∈ W'.powerset.filter (fun C => C.card = r),
              (2 * ((C.card : ℤ) + 2) * ((C.card : ℤ) + 2) - 6 * ((C.card : ℤ) + 2) - 7)) =
            ((5 : ℕ).choose r : ℤ) * (2 * ((r : ℤ) + 2) * ((r : ℤ) + 2) - 6 * ((r : ℤ) + 2) - 7) := by
        have eq1 : W'.powerset.filter (fun C => C.card = r) = W'.powersetCard r := by
          ext C; simp [mem_powersetCard]
        rw [sum_congr rfl (fun C hC => by rw [(mem_filter.mp hC).2]), sum_const, nsmul_eq_mul, eq1,
            card_powersetCard, hW'_card]
      rw [sum_congr rfl hfib]; decide
    let c (r : ℕ) : ℕ := ((W'.powersetCard r).filter (· ∈ U_ny)).card
    have hUny_sub : U_ny ⊆ W'.powerset := by
      intro B hB
      obtain ⟨hBU, hyB⟩ := mem_filter.mp hB
      exact mem_powerset.mpr (fun x hx => mem_erase.mpr ⟨fun h => hyB (h ▸ hx), mem_powerset.mp (hU_sub hBU) hx⟩)
    have hUny_up : ∀ A ∈ U_ny, ∀ B ∈ W'.powerset, A ⊆ B → B ∈ U_ny := by
      intro A hA B hB hAB
      have hBW : B ∈ W.powerset := mem_powerset.mpr ((mem_powerset.mp hB).trans (erase_subset _ _))
      have hyB : y ∉ B := fun h => (mem_erase.mp (mem_powerset.mp hB h)).1 rfl
      exact mem_filter.mpr ⟨hU_up A (mem_filter.mp hA).1 B hBW hAB, hyB⟩
    have hc0 : c 0 = 0 := by
      have : (W'.powersetCard 0).filter (· ∈ U_ny) = ∅ := by
        rw [powersetCard_zero, filter_singleton]
        have : (∅ : Finset (Fin 7)) ∉ U_ny := fun h => hU_no0 (mem_filter.mp h).1
        simp [this]
      unfold c; rw [this, card_empty]
    have hd14 : c 1 ≤ c 4 := by
      have h := powerset_layer_density_le W' U_ny 1 4 (by decide)
        (fun A hA B hB hAB => hUny_up A hA B (mem_powerset.mpr (mem_powersetCard.mp hB).1) hAB)
      simp only [card_powersetCard, hW'_card] at h
      norm_num [Nat.choose] at h; exact h
    have hd23 : c 2 ≤ c 3 := by
      have h := powerset_layer_density_le W' U_ny 2 3 (by decide)
        (fun A hA B hB hAB => hUny_up A hA B (mem_powerset.mpr (mem_powersetCard.mp hB).1) hAB)
      simp only [card_powersetCard, hW'_card] at h
      norm_num [Nat.choose] at h; exact h
    have hd24 : c 2 ≤ 2 * c 4 := by
      have h := powerset_layer_density_le W' U_ny 2 4 (by decide)
        (fun A hA B hB hAB => hUny_up A hA B (mem_powerset.mpr (mem_powersetCard.mp hB).1) hAB)
      simp only [card_powersetCard, hW'_card] at h
      norm_num [Nat.choose] at h
      change ((W'.powersetCard 2).filter (· ∈ U_ny)).card ≤ 2 * ((W'.powersetCard 4).filter (· ∈ U_ny)).card
      omega
    have hc4_le5 : c 4 ≤ 5 := by
      calc c 4 ≤ (W'.powersetCard 4).card := card_filter_le _ _
        _ = 5 := by rw [card_powersetCard, hW'_card]; decide
    have hUny_sum (g : ℕ → ℤ) :
        (∑ B ∈ U_ny, g B.card) = ∑ r ∈ range 6, (c r : ℤ) * g r := by
      have hto : ∀ B ∈ U_ny, B.card ∈ range 6 := fun B hB =>
        mem_range.mpr (by have := card_le_card (mem_powerset.mp (hUny_sub hB)); omega)
      rw [← sum_fiberwise_of_maps_to hto (fun B => g B.card)]
      apply sum_congr rfl
      intro r _
      have eq1 : U_ny.filter (fun B => B.card = r) = (W'.powersetCard r).filter (· ∈ U_ny) := by
        ext B; simp only [mem_filter, mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨mem_powerset.mp (hUny_sub h1), h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
      rw [sum_congr rfl (fun B hB => congrArg g (mem_filter.mp hB).2), sum_const, nsmul_eq_mul, eq1]
    have hUny_ord : 0 ≤ ∑ B ∈ U_ny, maskWeightedOrdinary (fun _ => 1) (insert 6 B) := by
      rw [sum_congr rfl (fun B hB => hScore_ord B (mem_powerset.mp (hU_sub (mem_filter.mp hB).1)))]
      rw [hUny_sum (fun r => 2 * ((r : ℤ) + 1) - 7)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      omega
    have hUny_int : -32 ≤ ∑ B ∈ U_ny, maskWeightedIntrinsic (fun _ => 1) (insert 6 B) := by
      rw [sum_congr rfl (fun B hB => hScore_int B (mem_powerset.mp (hU_sub (mem_filter.mp hB).1)))]
      rw [hUny_sum (fun r => 2 * ((r : ℤ) + 1) * ((r : ℤ) + 1) - 6 * ((r : ℤ) + 1) - 7)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      -- If c 4 = 0 then c 1 = c 2 = 0 too, so sum >= 0; if c 4 >= 1 then W' ∈ U_ny so c 5 = 1 (+29)!
      by_cases hc4z : c 4 = 0
      · omega
      · have hpos : 0 < ((W'.powersetCard 4).filter (· ∈ U_ny)).card := by unfold c at hc4z; omega
        obtain ⟨A4, hA4⟩ := card_pos.mp hpos
        have hW'in : W' ∈ U_ny := hUny_up A4 (mem_filter.mp hA4).2 W' (mem_powerset.mpr Subset.rfl)
          (mem_powersetCard.mp (mem_filter.mp hA4).1).1
        have hc5 : c 5 = 1 := by
          have eq1 : (W'.powersetCard 5).filter (· ∈ U_ny) = {W'} := by
            ext B; simp only [mem_filter, mem_powersetCard, mem_singleton]
            constructor
            · rintro ⟨⟨hsub, h5⟩, _⟩; exact eq_of_subset_of_card_le hsub (by omega)
            · rintro rfl; exact ⟨⟨Subset.rfl, hW'_card⟩, hW'in⟩
          unfold c; rw [eq1, card_singleton]
        omega
    constructor
    · rw [hJ_split, hOut_int, hIn_sum, hU_split, hUy_int]; omega
    · rw [hJ_split, hOut_ord, hIn_sum, hU_split, hUy_ord]; omega
  · have hU1' : ∀ y ∈ W, ({y} : Finset (Fin 7)) ∉ U := fun y hy h => hU1 ⟨y, hy, h⟩
    let u (r : ℕ) : ℕ := ((W.powersetCard r).filter (· ∈ U)).card
    have hW_card : W.card = 6 := by decide
    have hu0 : u 0 = 0 := by
      have : (W.powersetCard 0).filter (· ∈ U) = ∅ := by
        rw [powersetCard_zero, filter_singleton]; simp [hU_no0]
      unfold u; rw [this, card_empty]
    have hu1 : u 1 = 0 := by
      have : (W.powersetCard 1).filter (· ∈ U) = ∅ := by
        ext B; simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false, not_and]
        rintro ⟨hBW, hB1⟩ hBU
        obtain ⟨y, rfl⟩ := card_eq_one.mp hB1
        exact hU1' y (hBW (mem_singleton_self y)) hBU
      unfold u; rw [this, card_empty]
    have hu24 : u 2 ≤ u 4 := by
      have h := powerset_layer_density_le W U 2 4 (by decide)
        (fun A hA B hB hAB => hU_up A hA B (mem_powerset.mpr (mem_powersetCard.mp hB).1) hAB)
      simp only [card_powersetCard, hW_card] at h
      norm_num [Nat.choose] at h; exact h
    have hu3 : 8 ≤ u 3 := by
      have hbij : (J.filter (fun A => A.card = 4 ∧ (6 : Fin 7) ∈ A)).image (·.erase 6) ⊆
          (W.powersetCard 3).filter (· ∈ U) := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        obtain ⟨hAJ, hA4, h6A⟩ := mem_filter.mp hA
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem h6A, hA4]⟩,
          mem_image.mpr ⟨A, mem_filter.mpr ⟨hAJ, h6A⟩, rfl⟩⟩
        intro x hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
      have hinj : Set.InjOn (·.erase 6) ((J.filter (fun A => A.card = 4 ∧ (6 : Fin 7) ∈ A)) : Set (Finset (Fin 7))) := by
        intro A1 h1 A2 h2 h
        dsimp only at h
        rw [← insert_erase (mem_filter.mp h1).2.2, ← insert_erase (mem_filter.mp h2).2.2, h]
      calc 8 ≤ (J.filter (fun A => A.card = 4 ∧ (6 : Fin 7) ∈ A)).card := hFour6
        _ = ((J.filter (fun A => A.card = 4 ∧ (6 : Fin 7) ∈ A)).image (·.erase 6)).card :=
            (card_image_of_injOn hinj).symm
        _ ≤ u 3 := card_le_card hbij
    have hu4 : 10 ≤ u 4 := by
      obtain ⟨H0, hH0_sub, hH0_card⟩ := exists_subset_card_eq hu3
      let e6 : ↥W ≃ Fin 6 := Fintype.equivOfCardEq (by simp [hW_card])
      let lift (A : Finset (Fin 7)) : Finset (Fin 6) :=
        (univ : Finset (Fin 6)).filter (fun i => (e6.symm i).val ∈ A)
      have lift_card (A : Finset (Fin 7)) (hAW : A ⊆ W) : (lift A).card = A.card := by
        have hbij : (lift A).image (fun i => (e6.symm i).val) = A := by
          ext x; simp only [lift, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨_, hi, h⟩ => h ▸ hi, fun hx => ⟨e6 ⟨x, hAW hx⟩, by simpa using hx, by simp⟩⟩
        have hinj : Function.Injective (fun i : Fin 6 => (e6.symm i).val) :=
          fun i j h => e6.symm.injective (Subtype.ext h)
        calc (lift A).card = ((lift A).image (fun i => (e6.symm i).val)).card :=
              (card_image_of_injective _ hinj).symm
          _ = A.card := congrArg Finset.card hbij
      have lift_inj : Set.InjOn lift {A : Finset (Fin 7) | A ⊆ W} := by
        intro A hA B hB heq
        ext x
        by_cases hxW : x ∈ W
        · have hmem := Finset.ext_iff.mp heq (e6 ⟨x, hxW⟩); simpa [lift] using hmem
        · exact ⟨fun h => absurd (hA h) hxW, fun h => absurd (hB h) hxW⟩
      let H6 := H0.image lift
      have hH6_sub : H6 ⊆ (univ : Finset (Fin 6)).powersetCard 3 := by
        intro T6 hT6
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hT6
        have hT3 := mem_powersetCard.mp (mem_filter.mp (hH0_sub hT)).1
        exact mem_powersetCard.mpr ⟨subset_univ _, by rw [lift_card T hT3.1, hT3.2]⟩
      have hH6_card : H6.card = 8 := by
        have hinj : Set.InjOn lift (H0 : Set (Finset (Fin 7))) :=
          lift_inj.mono (fun T hT => (mem_powersetCard.mp (mem_filter.mp (hH0_sub hT)).1).1)
        unfold H6; rw [card_image_of_injOn hinj, hH0_card]
      have hKK := fin6_eight_triples_upper_shadow H6 hH6_sub hH6_card
      let U6 := ((univ : Finset (Fin 6)).powersetCard 4).filter (fun F => ∃ T ∈ H6, T ⊆ F)
      let down (F : Finset (Fin 6)) : Finset (Fin 7) := F.image (fun i => (e6.symm i).val)
      have down_inj : Function.Injective down := by
        intro F1 F2 heq
        have hinj : Function.Injective (fun i : Fin 6 => (e6.symm i).val) :=
          fun i j h => e6.symm.injective (Subtype.ext h)
        ext i
        have hmem := Finset.ext_iff.mp heq (e6.symm i).val
        simp only [down, mem_image] at hmem
        constructor
        · intro hi; obtain ⟨j, hj, hji⟩ := hmem.mp ⟨i, hi, rfl⟩
          exact (hinj hji) ▸ hj
        · intro hi; obtain ⟨j, hj, hji⟩ := hmem.mpr ⟨i, hi, rfl⟩
          exact (hinj hji) ▸ hj
      have hdown_sub : U6.image down ⊆ (W.powersetCard 4).filter (· ∈ U) := by
        intro F7 hF7
        obtain ⟨F, hF, rfl⟩ := mem_image.mp hF7
        obtain ⟨hF4, T6, hT6, hT6F⟩ := mem_filter.mp hF
        obtain ⟨T, hT0, rfl⟩ := mem_image.mp hT6
        have hTU : T ∈ U := (mem_filter.mp (hH0_sub hT0)).2
        have hTW : T ⊆ W := (mem_powersetCard.mp (mem_filter.mp (hH0_sub hT0)).1).1
        have hFW : down F ⊆ W := fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (e6.symm i).property
        have hTF : T ⊆ down F := fun x hx => by
          have hi : e6 ⟨x, hTW hx⟩ ∈ lift T := by simp [lift, hx]
          exact mem_image.mpr ⟨e6 ⟨x, hTW hx⟩, hT6F hi, by simp⟩
        have hinj : Function.Injective (fun i : Fin 6 => (e6.symm i).val) :=
          fun i j h => e6.symm.injective (Subtype.ext h)
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hFW, by rw [card_image_of_injective _ hinj, (mem_powersetCard.mp hF4).2]⟩,
          hU_up T hTU (down F) (mem_powerset.mpr hFW) hTF⟩
      calc 10 ≤ U6.card := hKK
        _ = (U6.image down).card := (card_image_of_injective _ down_inj).symm
        _ ≤ u 4 := card_le_card hdown_sub
    have hu5 : u 5 = 6 := by
      have eq1 : (W.powersetCard 5).filter (· ∈ U) = W.powersetCard 5 := by
        apply filter_true_of_mem
        intro B hB
        obtain ⟨hBW, hB5⟩ := mem_powersetCard.mp hB
        have h6B : (6 : Fin 7) ∉ B := fun h => (mem_erase.mp (hBW h)).1 rfl
        have h6 : (insert 6 B).card = 6 := by rw [card_insert_of_notMem h6B, hB5]
        have hJ := hTop6 (insert 6 B) (by omega)
        exact erase_insert h6B ▸ mem_image.mpr ⟨insert 6 B, mem_filter.mpr ⟨hJ, mem_insert_self _ _⟩, rfl⟩
      unfold u; rw [eq1, card_powersetCard, hW_card]; decide
    have hu6 : u 6 = 1 := by
      have eq1 : (W.powersetCard 6).filter (· ∈ U) = W.powersetCard 6 := by
        apply filter_true_of_mem
        intro B hB
        obtain ⟨hBW, hB6⟩ := mem_powersetCard.mp hB
        have h6B : (6 : Fin 7) ∉ B := fun h => (mem_erase.mp (hBW h)).1 rfl
        have h7 : (insert 6 B).card = 7 := by rw [card_insert_of_notMem h6B, hB6]
        have hJ := hTop6 (insert 6 B) (by omega)
        exact erase_insert h6B ▸ mem_image.mpr ⟨insert 6 B, mem_filter.mpr ⟨hJ, mem_insert_self _ _⟩, rfl⟩
      unfold u; rw [eq1, card_powersetCard, hW_card]; decide
    have hU_sum (g : ℕ → ℤ) :
        (∑ B ∈ U, g B.card) = ∑ r ∈ range 7, (u r : ℤ) * g r := by
      have hto : ∀ B ∈ U, B.card ∈ range 7 := fun B hB =>
        mem_range.mpr (by have := card_le_card (mem_powerset.mp (hU_sub hB)); omega)
      rw [← sum_fiberwise_of_maps_to hto (fun B => g B.card)]
      apply sum_congr rfl
      intro r _
      have eq1 : U.filter (fun B => B.card = r) = (W.powersetCard r).filter (· ∈ U) := by
        ext B; simp only [mem_filter, mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨mem_powerset.mp (hU_sub h1), h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
      rw [sum_congr rfl (fun B hB => congrArg g (mem_filter.mp hB).2), sum_const, nsmul_eq_mul, eq1]
    constructor
    · rw [hJ_split, hOut_int, hIn_sum,
          sum_congr rfl (fun B hB => hScore_int B (mem_powerset.mp (hU_sub hB))),
          hU_sum (fun r => 2 * ((r : ℤ) + 1) * ((r : ℤ) + 1) - 6 * ((r : ℤ) + 1) - 7)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      omega
    · rw [hJ_split, hOut_ord, hIn_sum,
          sum_congr rfl (fun B hB => hScore_ord B (mem_powerset.mp (hU_sub hB))),
          hU_sum (fun r => 2 * ((r : ℤ) + 1) - 7)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      omega

#print axioms fin6_eight_triples_upper_shadow
#print axioms reg14_c0_1_k6_law
end UnionClosedBoundary
