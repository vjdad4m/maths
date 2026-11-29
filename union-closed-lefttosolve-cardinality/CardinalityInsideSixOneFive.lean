import CardinalitySixTwoIntersectingTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- On a six-set with no generated quintic, the net loss from triples
after crediting quartics is at most six. -/
theorem six_inside_no_generated_five_triple_credit
    (F : Finset (Finset V)) (D : Finset V)
    (hD : D.card = 6)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hn : ∀ A ∈ F, A ⊆ D → A.card = 3 →
          ∀ B ∈ F, B ⊆ D → B.card = 3 → (A ∩ B).card ≠ 1) :
    3 * (F.filter (fun A => A ⊆ D ∧ A.card = 3)).card ≤
      6 + 6 * (F.filter (fun A => A ⊆ D ∧ A.card = 4)).card := by
  classical
  let T := F.filter (fun A => A ⊆ D ∧ A.card = 3)
  let Q := F.filter (fun A => A ⊆ D ∧ A.card = 4)
  change 3*T.card ≤ 6 + 6*Q.card
  by_cases hsmall : T.card ≤ 2
  · omega
  have i (A B : Finset V) (ha : A ∈ T) (hb : B ∈ T) : (A ∩ B).card ≠ 1 := by
    obtain ⟨haf,has,ha3⟩ := mem_filter.mp ha
    obtain ⟨hbf,hbs,hb3⟩ := mem_filter.mp hb
    exact hn A haf has ha3 B hbf hbs hb3
  have notDis (A B : Finset V) (ha : A ∈ T) (hb : B ∈ T) : (A ∩ B).card ≠ 0 := by
    intro hz
    obtain ⟨_,aD,a3⟩ := mem_filter.mp ha
    obtain ⟨_,bD,b3⟩ := mem_filter.mp hb
    have hab := card_union_add_card_inter A B
    have hAB : A ∪ B = D := eq_of_subset_of_card_le (union_subset aD bD) (by omega)
    have hAB' : Disjoint A B := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)
    have two : T ⊆ {A,B} := by
      intro C hC
      obtain ⟨_,hCD,hC3⟩ := mem_filter.mp hC
      have hpart : (C ∩ A) ∪ (C ∩ B) = C := by
        ext t
        constructor
        · intro h
          exact (mem_union.mp h).elim (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1)
        · intro h
          exact (mem_union.mp (hAB.symm ▸ hCD h)).elim
            (fun ha => mem_union_left _ (mem_inter.mpr ⟨h,ha⟩))
            (fun hb => mem_union_right _ (mem_inter.mpr ⟨h,hb⟩))
      have hd : Disjoint (C ∩ A) (C ∩ B) :=
        hAB'.mono inter_subset_right inter_subset_right
      have pair := card_union_of_disjoint hd
      rw [hpart,hC3] at pair
      have hn1 := i C A hC ha
      have hn2 := i C B hC hb
      have hh : C ⊆ A ∨ C ⊆ B := by
        rcases (show (C ∩ A).card = 3 ∨ (C ∩ B).card = 3 by omega) with e|e
        · have g : C ∩ A = C := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact Or.inl (g ▸ inter_subset_right)
        · have g : C ∩ B = C := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact Or.inr (g ▸ inter_subset_right)
      exact mem_insert.mpr (hh.imp (fun h => eq_of_subset_of_card_le h (by omega))
        (fun h => mem_singleton.mpr (eq_of_subset_of_card_le h (by omega))))
    have h := card_le_card two
    have h2 : ({A,B} : Finset (Finset V)).card ≤ 2 := card_insert_le _ _
    omega
  have hi (A B : Finset V) (ha : A ∈ T) (hb : B ∈ T) : 2 ≤ (A ∩ B).card := by
    have h := i A B ha hb
    have hn := notDis A B ha hb
    omega
  have ht4 := six_two_intersecting_triples_le_four T D hD (fun A ha => (mem_filter.mp ha).2)
    (fun A ha B hb => hi A B ha hb)
  obtain ⟨A,ha,B,hb,hne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨hAF,hAD,hA3⟩ := mem_filter.mp ha
  obtain ⟨hBF,hBD,hB3⟩ := mem_filter.mp hb
  have hlt : 3 < (A ∪ B).card := by
    by_contra! h
    exact hne ((eq_of_subset_of_card_le (show A ⊆ A ∪ B from subset_union_left) (by omega)).trans
      (eq_of_subset_of_card_le (show B ⊆ A ∪ B from subset_union_right) (by omega)).symm)
  have hInt := card_union_add_card_inter A B
  have inn := hi A B ha hb
  have hQ4 : (A ∪ B).card = 4 := by omega
  have hQ : 1 ≤ Q.card := card_pos.mpr
    ⟨A ∪ B,mem_filter.mpr ⟨hu _ hAF _ hBF,union_subset hAD hBD,hQ4⟩⟩
  omega

/-- On a six-set, one contained quintic still keeps the net triple loss
at six. Triples not in the quintic are almost completely forced. -/
theorem six_inside_at_most_one_five_triple_credit
    (F : Finset (Finset V)) (D : Finset V)
    (hD : D.card = 6)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h5 : (F.filter (fun A => A ⊆ D ∧ A.card = 5)).card ≤ 1) :
    3 * (F.filter (fun A => A ⊆ D ∧ A.card = 3)).card ≤
      6 + 6 * (F.filter (fun A => A ⊆ D ∧ A.card = 4)).card := by
  classical
  let T := F.filter (fun A => A ⊆ D ∧ A.card = 3)
  let Q := F.filter (fun A => A ⊆ D ∧ A.card = 4)
  let H := F.filter (fun A => A ⊆ D ∧ A.card = 5)
  change 3*T.card ≤ 6 + 6*Q.card
  have props (X : Finset V) (h : X ∈ T) : X ∈ F ∧ X ⊆ D ∧ X.card = 3 := mem_filter.mp h
  by_cases hsome : ∃ A ∈ T, ∃ B ∈ T, (A ∩ B).card = 1
  · obtain ⟨A,ha,B,hb,hI⟩ := hsome
    obtain ⟨hAf,hAd,hA3⟩ := props A ha
    obtain ⟨hBf,hBd,hB3⟩ := props B hb
    let W := A ∪ B
    have hWD : W ⊆ D := union_subset hAd hBd
    have hWf : W ∈ F := hu _ hAf _ hBf
    have hW5 : W.card = 5 := by
      have h := card_union_add_card_inter A B
      change W.card + (A ∩ B).card = A.card + B.card at h
      omega
    have hWH : W ∈ H := mem_filter.mpr ⟨hWf,hWD,hW5⟩
    have only (R : Finset V) (hR : R ∈ F) (hRD : R ⊆ D) (hR5 : R.card = 5) : R = W :=
      card_le_one.mp h5 R (mem_filter.mpr ⟨hR,hRD,hR5⟩) W hWH
    have hdif : (D \ W).card = 1 := by rw [card_sdiff_of_subset hWD,hD,hW5]
    obtain ⟨x,hx⟩ := card_eq_one.mp hdif
    have xdif : x ∈ D \ W := hx.symm ▸ mem_singleton_self _
    have hxW : x ∉ W := (mem_sdiff.mp xdif).2
    let In := T.filter (fun R => R ⊆ W)
    let Out := T.filter (fun R => ¬ R ⊆ W)
    let Choices := W.powersetCard 4
    let Quads := Q.filter (fun R => R ⊆ W)
    have hIQ (R : Finset V) (hR : R ∈ Out) :
        (R = insert x (A \ B) ∨ R = insert x (B \ A)) ∧
        ∃ J ∈ Q, ¬ J ⊆ W := by
      obtain ⟨hr,hRW⟩ := mem_filter.mp hR
      obtain ⟨hRf,hRD,hR3⟩ := props R hr
      have hxR : x ∈ R := by
        obtain ⟨v,hv,hvW⟩ := not_subset.mp hRW
        have hm : v ∈ D \ W := mem_sdiff.mpr ⟨hRD hv,hvW⟩
        rw [hx,mem_singleton] at hm
        exact hm ▸ hv
      let L := R.erase x
      have hL2 : L.card = 2 := by rw [card_erase_of_mem hxR,hR3]
      have hLW : L ⊆ W := by
        intro v hv
        by_contra h
        have hm : v ∈ D \ W := mem_sdiff.mpr ⟨hRD (mem_erase.mp hv).2,h⟩
        rw [hx,mem_singleton] at hm
        exact (mem_erase.mp hv).1 hm
      have a0 : x ∉ A := fun ha => hxW (mem_union_left _ ha)
      have b0 : x ∉ B := fun hb => hxW (mem_union_right _ hb)
      have hRA : R ∩ A ⊆ L := fun v hv =>
        mem_erase.mpr ⟨fun e => a0 (e ▸ (mem_inter.mp hv).2),(mem_inter.mp hv).1⟩
      have hRB : R ∩ B ⊆ L := fun v hv =>
        mem_erase.mpr ⟨fun e => b0 (e ▸ (mem_inter.mp hv).2),(mem_inter.mp hv).1⟩
      have n1 (J : Finset V) (hf : J ∈ F) (hd : J ⊆ D) (hJ3 : J.card = 3) :
          (R ∩ J).card ≠ 1 := by
        intro h
        have hh := card_union_add_card_inter R J
        have e := only (R ∪ J) (hu _ hRf _ hf) (union_subset hRD hd) (by omega)
        exact hxW (e ▸ mem_union_left _ hxR)
      have eA := n1 A hAf hAd hA3
      have eB := n1 B hBf hBd hB3
      have cA := card_le_card hRA
      have cB := card_le_card hRB
      have partition : (R ∩ A) ∪ (R ∩ B) = L := by
        apply subset_antisymm (union_subset hRA hRB)
        intro v hv
        have hX := mem_union.mp (hLW hv)
        exact hX.elim (fun h => mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp hv).2,h⟩))
          (fun h => mem_union_right _ (mem_inter.mpr ⟨(mem_erase.mp hv).2,h⟩))
      have notboth : ¬ ((R ∩ A).card = 2 ∧ (R ∩ B).card = 2) := by
        rintro ⟨ha2,hb2⟩
        have ha' := eq_of_subset_of_card_le hRA (by omega)
        have hb' := eq_of_subset_of_card_le hRB (by omega)
        have habL : L ⊆ A ∩ B := subset_inter (ha' ▸ inter_subset_right) (hb' ▸ inter_subset_right)
        have bound := card_le_card habL
        omega
      have summ := card_union_le (R ∩ A) (R ∩ B)
      rw [partition,hL2] at summ
      have exactly : ((R ∩ A).card = 2 ∧ (R ∩ B).card = 0) ∨
          ((R ∩ A).card = 0 ∧ (R ∩ B).card = 2) := by omega
      have shaped (J K : Finset V) (hJL : R ∩ J ⊆ L)
          (hInt : (J ∩ K).card = 1) (hJ : J.card = 3)
          (h2 : (R ∩ J).card = 2) (h0 : (R ∩ K).card = 0) :
          R = insert x (J \ K) := by
        have hh : (J \ K).card = 2 := by rw [card_sdiff,inter_comm K J,hInt,hJ]
        have eq1 : R ∩ J = L := eq_of_subset_of_card_le hJL (by omega)
        have sub : L ⊆ J \ K := by
          intro v hv
          have hRj : v ∈ R ∩ J := eq1.symm ▸ hv
          exact mem_sdiff.mpr ⟨(mem_inter.mp hRj).2,fun hk =>
            notMem_empty v (card_eq_zero.mp h0 ▸ mem_inter.mpr ⟨(mem_inter.mp hRj).1,hk⟩)⟩
        have e : L = J \ K := eq_of_subset_of_card_le sub (by omega)
        exact (insert_erase hxR).symm.trans (congrArg (insert x) e)
      have quad (J : Finset V) (hf : J ∈ F) (hd : J ⊆ D) (hJ : J.card = 3)
          (h2 : (R ∩ J).card = 2) : ∃ Z ∈ Q, ¬ Z ⊆ W := by
        have hi := card_union_add_card_inter R J
        exact ⟨R ∪ J,mem_filter.mpr ⟨hu _ hRf _ hf,union_subset hRD hd,by omega⟩,
          fun h => hxW (h (mem_union_left _ hxR))⟩
      rcases exactly with ⟨ha2,hb0⟩ | ⟨ha0,hb2⟩
      · exact ⟨Or.inl (shaped A B hRA hI hA3 ha2 hb0),quad A hAf hAd hA3 ha2⟩
      · exact ⟨Or.inr (shaped B A hRB (by rwa [inter_comm]) hB3 hb2 ha0),quad B hBf hBd hB3 hb2⟩
    have o1 : Out.card ≤ 1 := by
      apply card_le_one.mpr
      intro R hr R' hr'
      by_contra ne
      have noCross (a : Finset V) (ha : a ∈ Out) (b : Finset V) (hb : b ∈ Out)
          (h1 : a = insert x (A \ B)) (h2 : b = insert x (B \ A)) : False := by
        obtain ⟨af,ad,_⟩ := props a (mem_filter.mp ha).1
        obtain ⟨bf,bd,_⟩ := props b (mem_filter.mp hb).1
        have l2 : (A \ B).card = 2 := by rw [card_sdiff,inter_comm B A,hA3,hI]
        have r2 : (B \ A).card = 2 := by rw [card_sdiff,hB3,hI]
        have ds : Disjoint (A \ B) (B \ A) := by
          apply disjoint_left.mpr
          intro t h1 h2
          exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
        have hj : a ∪ b = insert x ((A \ B) ∪ (B \ A)) := by
          rw [h1,h2]
          ext t
          simp
        have xNo : x ∉ (A \ B) ∪ (B \ A) := by
          intro hxU
          exact hxW ((mem_union.mp hxU).elim (fun h => mem_union_left _ (mem_sdiff.mp h).1)
            (fun h => mem_union_right _ (mem_sdiff.mp h).1))
        have c5 : (a ∪ b).card = 5 := by rw [hj,card_insert_of_notMem xNo,card_union_of_disjoint ds,l2,r2]
        have eq := only _ (hu _ af _ bf) (union_subset ad bd) c5
        exact hxW (eq ▸ (hj.symm ▸ mem_insert_self x _))
      rcases (hIQ R hr).1 with h|h <;> rcases (hIQ R' hr').1 with hh|hh
      · exact ne (h.trans hh.symm)
      · exact noCross R hr R' hr' h hh
      · exact noCross R' hr' R hr hh h
      · exact ne (h.trans hh.symm)
    have insum : In.card + Out.card = T.card := card_filter_add_card_filter_not _
    have hIn2 : 2 ≤ In.card := by
      apply one_lt_card.mpr
      refine ⟨A,mem_filter.mpr ⟨ha,subset_union_left⟩,B,mem_filter.mpr ⟨hb,subset_union_right⟩,?_⟩
      intro e; subst B; rw [inter_self] at hI; omega
    have cChoices : Choices.card = 5 := by rw [card_powersetCard,hW5]; decide
    have qSub : Quads ⊆ Choices := fun K hK => mem_powersetCard.mpr
      ⟨(mem_filter.mp hK).2,(mem_filter.mp (mem_filter.mp hK).1).2.2⟩
    have inlet (R : Finset V) (hR : R ∈ In) :
        ((Choices.filter (fun K => R ⊆ K)).card) = 2 := by
      obtain ⟨hRt,hRW⟩ := mem_filter.mp hR
      have hR3 := (props R hRt).2.2
      let A := Choices.filter (fun K => R ⊆ K)
      let map1 (K : Finset V) := K \ R
      have eqA : A.image map1 = (W \ R).powersetCard 1 := by
        ext K
        constructor
        · intro h
          obtain ⟨J,hJ,rfl⟩ := mem_image.mp h
          obtain ⟨hJq,hRJ⟩ := mem_filter.mp hJ
          obtain ⟨hJW,hJ4⟩ := mem_powersetCard.mp hJq
          exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ hJW,
            by dsimp only [map1]; rw [card_sdiff_of_subset hRJ,hJ4,hR3]⟩
        · intro h
          obtain ⟨hK,hK1⟩ := mem_powersetCard.mp h
          have dd : Disjoint K R := disjoint_left.mpr (fun v hv hr => (mem_sdiff.mp (hK hv)).2 hr)
          have hrk : R ⊆ K ∪ R := subset_union_right
          have hk4 : (K ∪ R).card = 4 := by rw [card_union_of_disjoint dd,hK1,hR3]
          have d : map1 (K ∪ R) = K := by
            ext v
            constructor
            · intro hv
              obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
              exact (mem_union.mp h1).resolve_right h2
            · intro hv
              exact mem_sdiff.mpr ⟨mem_union_left _ hv,fun h => disjoint_left.mp dd hv h⟩
          exact mem_image.mpr ⟨_,mem_filter.mpr
            ⟨mem_powersetCard.mpr ⟨union_subset (hK.trans sdiff_subset) hRW,hk4⟩,hrk⟩,d⟩
      have ce : (A.image map1).card = A.card := by
        apply card_image_of_injOn
        intro J hJ K hK e
        have eq := congrArg (fun t => t ∪ R) e
        change (J \ R) ∪ R = (K \ R) ∪ R at eq
        rwa [sdiff_union_of_subset (mem_filter.mp hJ).2,sdiff_union_of_subset (mem_filter.mp hK).2] at eq
      change A.card = 2
      rw [← ce,eqA,card_powersetCard,card_sdiff_of_subset hRW,hW5,hR3]
      decide
    have sumcap (J : Finset V) (hJ : J ∈ Choices) :
        (In.filter (fun R => R ⊆ J)).card ≤ 1 + (if J ∈ Quads then 3 else 0) := by
      let L := In.filter (fun R => R ⊆ J)
      change L.card ≤ _
      by_cases qj : J ∈ Quads
      · have hSub : L ⊆ J.powersetCard 3 := fun R hR => mem_powersetCard.mpr
          ⟨(mem_filter.mp hR).2,(props R (mem_filter.mp (mem_filter.mp hR).1).1).2.2⟩
        have hd := card_le_card hSub
        rw [card_powersetCard,(mem_powersetCard.mp hJ).2] at hd
        exact (by simpa [qj] using hd)
      · simp only [qj,if_false,add_zero]
        apply card_le_one.mpr
        intro P hP R hR
        by_contra ne
        obtain ⟨hp,hPJ⟩ := mem_filter.mp hP
        obtain ⟨hr,hRJ⟩ := mem_filter.mp hR
        have a := props P (mem_filter.mp hp).1
        have b := props R (mem_filter.mp hr).1
        have hJ4 := (mem_powersetCard.mp hJ).2
        have hlt : 3 < (P ∪ R).card := by
          by_contra! h
          have eP : P = P ∪ R := eq_of_subset_of_card_le subset_union_left (by omega)
          have eR : R = P ∪ R := eq_of_subset_of_card_le subset_union_right (by omega)
          exact ne (eP.trans eR.symm)
        have hEq : P ∪ R = J := eq_of_subset_of_card_le (union_subset hPJ hRJ) (by omega)
        have hjF : J ∈ F := hEq ▸ hu _ a.1 _ b.1
        have hh : J ∈ Q := mem_filter.mpr ⟨hjF,(mem_powersetCard.mp hJ).1.trans hWD,hJ4⟩
        exact qj (mem_filter.mpr ⟨hh,(mem_powersetCard.mp hJ).1⟩)
    have incidences : ∑ J ∈ Choices, (In.filter (fun R => R ⊆ J)).card = In.card*2 := by
      calc
        _ = ∑ J ∈ Choices, ∑ R ∈ In, (if R ⊆ J then 1 else 0) := by
          apply sum_congr rfl
          intro J _
          rw [← sum_filter]; simp
        _ = ∑ R ∈ In, ∑ J ∈ Choices, (if R ⊆ J then 1 else 0) := sum_comm
        _ = ∑ _R ∈ In, 2 := by
          apply sum_congr rfl
          intro R hr
          rw [← sum_filter]
          simpa using inlet R hr
        _ = _ := by simp
    have bound := sum_le_sum sumcap
    rw [incidences,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,cChoices,← sum_filter] at bound
    have same : Choices.filter (fun J => J ∈ Quads) = Quads := by
      ext J
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨qSub h,h⟩⟩
    rw [same,sum_const,nsmul_eq_mul] at bound
    change In.card * 2 ≤ 5 + Quads.card * 3 at bound
    have hQle := card_le_card (filter_subset (fun J : Finset V => J ⊆ W) Q)
    change Quads.card ≤ Q.card at hQle
    by_cases out0 : Out.card = 0
    · omega
    · obtain ⟨R,hR⟩ := card_pos.mp (show 0 < Out.card by omega)
      obtain ⟨J,hJ,hJW⟩ := (hIQ R hR).2
      have hQrest := card_le_card (show insert J Quads ⊆ Q from insert_subset_iff.mpr ⟨hJ,filter_subset _ _⟩)
      have hn : J ∉ Quads := fun h => hJW (mem_filter.mp h).2
      rw [card_insert_of_notMem hn] at hQrest
      omega
  · push Not at hsome
    apply six_inside_no_generated_five_triple_credit F D hD hu
    intro A ha had hA3 B hb hbd hB3
    exact hsome A (mem_filter.mpr ⟨ha,had,hA3⟩) B (mem_filter.mpr ⟨hb,hbd,hB3⟩)

#print axioms six_inside_at_most_one_five_triple_credit
end UnionClosedBoundary
