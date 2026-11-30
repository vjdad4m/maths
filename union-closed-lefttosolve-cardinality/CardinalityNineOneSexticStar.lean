import CardinalityNineOneSexticStarLinks
import CardinalityNineDirectCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- There are at most seven different triples on nine points that
contain two specified distinct points. -/
private theorem two_points_at_most_seven_triples
    (T : Finset (Finset V)) (U : Finset V) (x y : V)
    (hU : U.card = 9) (xu : x ∈ U) (yu : y ∈ U) (xy : x ≠ y)
    (rank : ∀ A ∈ T, A.card = 3)
    (sub : ∀ A ∈ T, A ⊆ U) (xs : ∀ A ∈ T, x ∈ A) :
    (T.filter fun A => y ∈ A).card ≤ 7 := by
  classical
  let W := (U.erase x).erase y
  let R := W.image (fun z => ({x,y,z} : Finset V))
  have d : W.card = 7 := by
    unfold W
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,yu⟩),card_erase_of_mem xu,hU]
  have subR : (T.filter fun A => y ∈ A) ⊆ R := by
    intro A hA
    obtain ⟨aT,yA⟩ := mem_filter.mp hA
    have xA := xs _ aT
    have yB : y ∈ A.erase x := mem_erase.mpr ⟨Ne.symm xy,yA⟩
    have c : ((A.erase x).erase y).card = 1 := by
      rw [card_erase_of_mem yB,card_erase_of_mem xA,rank _ aT]
    obtain ⟨z,ez⟩ := card_eq_one.mp c
    have zi : z ∈ (A.erase x).erase y := ez.symm ▸ mem_singleton_self _
    obtain ⟨zy,zt⟩ := mem_erase.mp zi
    obtain ⟨zx,za⟩ := mem_erase.mp zt
    have zr : z ∈ W := mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,sub _ aT za⟩⟩
    have eq : ({x,y,z} : Finset V) = A := by
      rw [← ez,insert_erase yB,insert_erase xA]
    exact mem_image.mpr ⟨z,zr,eq⟩
  exact (card_le_card subR).trans (card_image_le.trans_eq d)

/-- A large triple star pays for every seven-set missing its center
by extending that set to a distinct octic that contains the center. -/
theorem nine_star_sevens_charge_to_octics
    (F : Finset (Finset V)) (U : Finset V) (x : V)
    (hU : U.card = 9) (xu : x ∈ U)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (star : ∀ A ∈ F, A.card = 3 → x ∈ A)
    (many : 8 ≤ (F.filter (fun A => A.card = 3)).card) :
    (F.filter (fun A => A.card = 7 ∧ x ∉ A)).card ≤
      (F.filter (fun A => A.card = 8 ∧ x ∈ A)).card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let D := F.filter (fun A => A.card = 7 ∧ x ∉ A)
  let G := F.filter (fun A => A.card = 8 ∧ x ∈ A)
  have push (A : Finset V) (aD : A ∈ D) : insert x A ∈ G := by
    obtain ⟨aF,a7,ax⟩ := mem_filter.mp aD
    have aU := hsub _ aF
    have b8 : (insert x A).card = 8 := by rw [card_insert_of_notMem ax,a7]
    have bU : insert x A ⊆ U := insert_subset_iff.mpr ⟨xu,aU⟩
    have c : (U \ insert x A).card = 1 := by rw [card_sdiff_of_subset bU,hU,b8]
    obtain ⟨y,eq⟩ := card_eq_one.mp c
    have yNot := mem_sdiff.mp (eq.symm ▸ mem_singleton_self y : y ∈ U \ insert x A)
    have xy : x ≠ y := fun e => yNot.2 (e ▸ mem_insert_self _ _)
    have f7 := two_points_at_most_seven_triples T U x y hU xu yNot.1 xy
      (fun _ h => (mem_filter.mp h).2) (fun _ h => hsub _ (mem_filter.mp h).1)
      (fun _ h => star _ (mem_filter.mp h).1 (mem_filter.mp h).2)
    have hT : ((T.filter fun A => y ∈ A).card < T.card) := by
      change 8 ≤ T.card at many
      omega
    obtain ⟨B,bT,byT⟩ : ∃ B ∈ T, y ∉ B := by
      by_contra! no
      have e : T.filter (fun A => y ∈ A) = T := filter_eq_self.mpr no
      rw [e] at hT
      exact (lt_irrefl _ hT)
    obtain ⟨bF,b3⟩ := mem_filter.mp bT
    have bI : B ⊆ insert x A := by
      intro z hz
      by_contra! n
      have zm : z ∈ U \ insert x A := mem_sdiff.mpr ⟨hsub _ bF hz,n⟩
      rw [eq,mem_singleton] at zm
      exact byT (zm ▸ hz)
    have BU : B ∪ A = insert x A := by
      apply Subset.antisymm
      · exact union_subset bI (subset_insert _ _)
      · intro z hz
        rcases mem_insert.mp hz with rfl|ha
        · exact mem_union_left _ (star _ bF b3)
        · exact mem_union_right _ ha
    exact mem_filter.mpr ⟨BU ▸ hu _ bF _ aF,b8,mem_insert_self _ _⟩
  have equal : (D.image (insert x)).card = D.card := by
    apply card_image_of_injOn
    intro A aD B bD e
    have neA : x ∉ A := (mem_filter.mp aD).2.2
    have neB : x ∉ B := (mem_filter.mp bD).2.2
    have v := congrArg (fun C : Finset V => C.erase x) e
    rwa [erase_insert neA,erase_insert neB] at v
  rw [← equal]
  exact card_le_card (fun Y hY => by
    obtain ⟨A,aD,rfl⟩ := mem_image.mp hY
    exact push A aD)

set_option maxHeartbeats 700000 in
theorem cardinalityWeighted_nine_one_six_many_triples
    (F : Finset (Finset V)) (U S : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (s6 : S.card = 6) (uniq : ∀ A ∈ F, A.card = 6 → A = S)
    (many : 21 ≤ (F.filter (fun A => A.card = 3)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  have hi (A : Finset V) (ha : A ∈ T) (B : Finset V) (hb : B ∈ T) : (A ∩ B).Nonempty :=
    nine_one_sextic_many_triples_intersect F U S hU hsub hu s6 uniq many
      A (mem_filter.mp ha).1 B (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
  obtain ⟨x,hx⟩ := intersecting_triples_nine_twenty_common U T hU (fun A ha => (mem_filter.mp ha).2)
    (fun A ha => hsub _ (mem_filter.mp ha).1) hi (by change 21 ≤ T.card at many; omega)
  have star (A : Finset V) (ha : A ∈ F) (a3 : A.card = 3) : x ∈ A :=
    hx A (mem_filter.mpr ⟨ha,a3⟩)
  have xu : x ∈ U := by
    have t : 0 < T.card := (by change 21 ≤ T.card at many; omega)
    obtain ⟨A,hA⟩ := card_pos.mp t
    exact hsub _ (mem_filter.mp hA).1 (hx _ hA)
  have large (A : Finset V) (hA : A ∈ F) (r : A.card = 4 ∨ (A.card = 5 ∧ A ≠ S.erase x)) : x ∈ A :=
    nine_one_sextic_star_links F U S x hU xu hsub hu s6 uniq star many A hA r
  let Bad5 := F.filter (fun A => A.card = 5 ∧ x ∉ A)
  let Bad6 := F.filter (fun A => A.card = 6 ∧ x ∉ A)
  let Bad7 := F.filter (fun A => A.card = 7 ∧ x ∉ A)
  let Bad8 := F.filter (fun A => A.card = 8 ∧ x ∉ A)
  let Good8 := F.filter (fun A => A.card = 8 ∧ x ∈ A)
  let Empty := F.filter (fun A => A.card = 0)
  have b5 : Bad5.card ≤ 1 := by
    apply card_le_one.mpr
    intro A a B b
    have eq (A : Finset V) (a : A ∈ Bad5) : A = S.erase x := by
      obtain ⟨aF,a5,ax⟩ := mem_filter.mp a
      by_contra! e
      exact ax (large _ aF (Or.inr ⟨a5,e⟩))
    exact (eq _ a).trans (eq _ b).symm
  have b6 : Bad6.card ≤ 1 := by
    apply card_le_one.mpr
    intro A a B b
    have eq (A : Finset V) (a : A ∈ Bad6) : A = S := by
      obtain ⟨aF,a6,_⟩ := mem_filter.mp a
      exact uniq _ aF a6
    exact (eq _ a).trans (eq _ b).symm
  have b7 : Bad7.card ≤ Good8.card := nine_star_sevens_charge_to_octics F U x
    hU xu hsub hu star (by change 21 ≤ T.card at many; change 8 ≤ T.card; omega)
  have b8 : Bad8.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    have obj (C : Finset V) (hC : C ∈ Bad8) : C = U.erase x := by
      obtain ⟨hf,hr,hx⟩ := mem_filter.mp hC
      exact eq_of_subset_of_card_le (fun y hy => mem_erase.mpr ⟨fun e => hx (e ▸ hy),hsub _ hf hy⟩)
        (by rw [card_erase_of_mem xu,hU,hr])
    exact (obj _ hA).trans (obj _ hB).symm
  have eb : Empty.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    exact (card_eq_zero.mp (mem_filter.mp hA).2).trans ((card_eq_zero.mp (mem_filter.mp hB).2).symm)
  have each (A : Finset V) (ha : A ∈ F) :
      (if A.card = 3 then (3:ℤ) else 0) + (if A = U then 9 else 0) +
      (if A.card = 8 ∧ x ∈ A then 8 else 0) - (if A.card = 0 then 1 else 0) -
      (if A.card = 5 ∧ x ∉ A then 6 else 0) - (if A.card = 6 ∧ x ∉ A then 7 else 0) -
      (if A.card = 7 ∧ x ∉ A then 8 else 0) - (if A.card = 8 ∧ x ∉ A then 9 else 0) ≤
      contribution x A := by
    by_cases e : A = U
    · subst A
      simp [hU,xu,contribution]
    have cap := card_le_card (hsub _ ha)
    rw [hU] at cap
    have n9 : A.card ≠ 9 := fun r => e (eq_of_subset_of_card_le (hsub _ ha) (by omega))
    have sa : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases n : A.Nonempty
      · exact Or.inr (hmin _ ha n)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp n))
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
        A.card = 6 ∨ A.card = 7 ∨ A.card = 8 by omega) with h0|h3|h4|h5|h6|h7|h8
    · have a := card_eq_zero.mp h0
      simpa [a,contribution] using (show (if A = U then (9:ℤ) else 0) ≤ 0 by simp [e])
    · simp [h3,e,contribution,star _ ha h3]
    · simp [h4,e,contribution,large _ ha (Or.inl h4)]
    · by_cases a : x ∈ A <;> simp [h5,e,contribution,a]
    · by_cases a : x ∈ A <;> simp [h6,e,contribution,a]
    · by_cases a : x ∈ A <;> simp [h7,e,contribution,a]
    · by_cases a : x ∈ A <;> simp [h8,e,contribution,a]
  have hUone : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    intro eq
    exact eq.symm ▸ htop
  have tot := sum_le_sum each
  simp only [sum_sub_distrib,sum_add_distrib,← sum_filter,hUone,sum_const,nsmul_eq_mul,
    card_singleton,Int.ofNat_one,one_mul,mul_one] at tot
  change (T.card : ℤ)*3+9+(Good8.card : ℤ)*8-Empty.card-(Bad5.card : ℤ)*6-
    (Bad6.card : ℤ)*7-(Bad7.card : ℤ)*8-(Bad8.card : ℤ)*9 ≤ score F x at tot
  refine ⟨x,(score_nonneg_iff F x).mp ?_⟩
  change 21 ≤ T.card at many
  omega

/-- With exactly one sextic, large triple stars or enough combined
seven- and eight-set credit certify the weighted inequality. -/
theorem cardinalityWeighted_nine_one_six_high_credit
    (F : Finset (Finset V)) (U S : Finset V)
    (htop : U ∈ F) (hU : U.card = 9) (sF : S ∈ F) (s6 : S.card = 6)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (uniq : ∀ A ∈ F, A.card = 6 → A = S)
    (credit : 394 ≤ 33*(F.filter (fun A => A.card = 7)).card + 55*(F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  by_cases many : 21 ≤ (F.filter (fun A => A.card = 3)).card
  · exact cardinalityWeighted_nine_one_six_many_triples F U S htop hU hsub hu hmin s6 uniq many
  have q := nine_one_sextic_quartics_at_most_twenty_one F U S hU hsub hu s6 uniq
  have s : 1 ≤ (F.filter (fun A => A.card = 6)).card :=
    card_pos.mpr ⟨S,mem_filter.mpr ⟨sF,s6⟩⟩
  apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
  omega

#print axioms nine_star_sevens_charge_to_octics
#print axioms cardinalityWeighted_nine_one_six_many_triples
#print axioms cardinalityWeighted_nine_one_six_high_credit
end UnionClosedBoundary
