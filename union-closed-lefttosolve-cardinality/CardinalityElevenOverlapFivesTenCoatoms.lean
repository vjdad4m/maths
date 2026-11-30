import CardinalityOverlapFiveCredits
import CardinalityElevenRankCredit
import CardinalityElevenQuarticSharpUnions
import CardinalityTriplesParity

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 16000

private theorem proper_inter_card {A C : Finset V} (eq : A.card=C.card) (ne : A≠C) :
    (A∩C).card < A.card := by
  by_contra! h
  have a := eq_of_subset_of_card_le (inter_subset_left : A∩C⊆A) h
  have c := eq_of_subset_of_card_le (inter_subset_right : A∩C⊆C) (eq ▸ h)
  exact ne (a.symm.trans c)

/-- The eleven-point rank budget also works for exactly two quintics
whose intersection is a singleton, when at least ten ten-sets are present. -/
theorem cardinalityWeighted_eleven_ten_coatoms_overlap_two_fives
    (F : Finset (Finset V)) (U B C : Finset V) (z : V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ D∈F, A∪D∈F)
    (all : 10≤(F.filter (fun A => A.card=10)).card)
    (two : F.filter (fun A => A.card=5) = {B,C}) (ov : B∩C={z}) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro D hD
      simpa using (mem_filter.mp hD).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A∈F) (hn : A.Nonempty) : 3≤A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  have bP : B∈F.filter (fun A => A.card=5) := by rw [two]; simp
  have cP : C∈F.filter (fun A => A.card=5) := by rw [two]; simp
  obtain ⟨bF,b5⟩ := mem_filter.mp bP
  obtain ⟨cF,c5⟩ := mem_filter.mp cP
  have cls (A : Finset V) (aF : A∈F) (a5 : A.card=5) : A=B∨A=C := by
    have z : A ∈ F.filter (fun D => D.card=5) := mem_filter.mpr ⟨aF,a5⟩
    rwa [two,mem_insert,mem_singleton] at z
  let I (r : ℕ) (e : Bool) := F.filter fun A => A.card=r ∧
    (A⊆B ∨ A⊆C) ∧ ((z∈A)↔e=true)
  let O (r : ℕ) := F.filter fun A => A.card=r ∧ ¬(A⊆B ∨ A⊆C)
  have sep (r : ℕ) : F.filter (fun A => A.card=r) = I r false∪I r true∪O r := by
    ext A
    simp only [I, O, mem_filter, mem_union, Bool.false_eq_true, iff_false, iff_true]
    tauto
  have upper (r : ℕ) : (F.filter (fun A => A.card=r)).card ≤
      (I r false).card+(I r true).card+(O r).card := by
    rw [sep r]
    have q := card_union_le (I r false) (I r true)
    exact (card_union_le _ _).trans (Nat.add_le_add_right q _)
  have credit30 : (I 3 false).card ≤ (F.filter (fun A => A.card=8)).card :=
    overlap_five_inside_credit F B C z bF cF b5 c5 ov hu 3 false (by decide)
  have credit31 : (I 3 true).card ≤ (F.filter (fun A => A.card=7)).card :=
    overlap_five_inside_credit F B C z bF cF b5 c5 ov hu 3 true (by decide)
  have credit41 : (I 4 true).card ≤ (F.filter (fun A => A.card=8)).card :=
    overlap_five_inside_credit F B C z bF cF b5 c5 ov hu 4 true (by decide)
  have ov' : C∩B={z} := (inter_comm C B).trans ov
  have bz : z∈B := (mem_inter.mp (show z∈B∩C by rw [ov]; simp)).1
  have cz : z∈C := (mem_inter.mp (show z∈B∩C by rw [ov]; simp)).2
  have b4' : (B.erase z).card=4 := by rw [card_erase_of_mem bz,b5]
  have c4' : (C.erase z).card=4 := by rw [card_erase_of_mem cz,c5]
  have nonroot_count (r : ℕ) : (I r false).card ≤ 2*Nat.choose 4 r := by
    have u : I r false⊆(B.erase z).powersetCard r∪(C.erase z).powersetCard r := by
      intro A aI
      obtain ⟨_,ar,s,na⟩ := mem_filter.mp aI
      have no : z∉A := by simpa using na
      exact mem_union.mpr (s.imp
        (fun ab => mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨by rintro rfl; exact no hx,ab hx⟩,ar⟩)
        (fun ac => mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨by rintro rfl; exact no hx,ac hx⟩,ar⟩))
    have h := (card_le_card u).trans (card_union_le _ _)
    rw [card_powersetCard,card_powersetCard,b4',c4'] at h
    omega
  have n30 : (I 3 false).card≤8 := nonroot_count 3
  have n40 : (I 4 false).card≤2 := nonroot_count 4
  have not_both (A D : Finset V) (aI : A∈I 3 true) (dI : D∈I 3 true)
      (aB : A⊆B) (dC : D⊆C) : False := by
    obtain ⟨aF,a3,_,az⟩ := mem_filter.mp aI
    obtain ⟨dF,d3,_,dz⟩ := mem_filter.mp dI
    have es : A∩D={z} := by
      apply Subset.antisymm
      · intro x hx
        rw [←ov]
        exact mem_inter.mpr ⟨aB (mem_inter.mp hx).1,dC (mem_inter.mp hx).2⟩
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨az.mpr rfl,dz.mpr rfl⟩)
    have cd := card_union_add_card_inter A D
    rw [es,card_singleton,a3,d3] at cd
    rcases cls _ (hu _ aF _ dF) (by omega) with e|e
    · have sx : D⊆B∩C := subset_inter (e ▸ subset_union_right) dC
      rw [ov] at sx
      have k := card_le_card sx
      rw [card_singleton,d3] at k
      omega
    · have sx : A⊆B∩C := subset_inter aB (e ▸ subset_union_left)
      rw [ov] at sx
      have k := card_le_card sx
      rw [card_singleton,a3] at k
      omega
  have root_one_side : (∀ A∈I 3 true, A⊆B) ∨ (∀ A∈I 3 true, A⊆C) := by
    by_cases h : ∃ A∈I 3 true, A⊆B
    · obtain ⟨A,aI,ab⟩ := h
      exact Or.inl (fun D dI => ((mem_filter.mp dI).2.2.1).resolve_right
        (fun dc => not_both A D aI dI ab dc))
    · exact Or.inr (fun A aI => ((mem_filter.mp aI).2.2.1).resolve_left
        (fun ab => h ⟨A,aI,ab⟩))
  have n31 : (I 3 true).card≤6 := by
    have one (S : Finset V) (S4 : (S.erase z).card=4)
        (side : ∀ A∈I 3 true, A⊆S) : (I 3 true).card≤6 := by
      have inj : Set.InjOn (fun A : Finset V => A.erase z) (↑(I 3 true) : Set (Finset V)) := by
        intro A aI D dI eq
        have aZ := ((mem_filter.mp (show A∈I 3 true from aI)).2.2.2).mpr rfl
        have dZ := ((mem_filter.mp (show D∈I 3 true from dI)).2.2.2).mpr rfl
        simpa [aZ,dZ] using congrArg (insert z) eq
      have fit : (I 3 true).image (fun A : Finset V => A.erase z)⊆(S.erase z).powersetCard 2 := by
        intro A aI
        obtain ⟨X,xI,rfl⟩ := mem_image.mp aI
        have xZ := ((mem_filter.mp xI).2.2.2).mpr rfl
        exact mem_powersetCard.mpr ⟨erase_subset_erase _ (side X xI),
          by rw [card_erase_of_mem xZ,(mem_filter.mp xI).2.1]⟩
      have b := card_le_card fit
      rwa [card_image_of_injOn inj,card_powersetCard,S4] at b
    exact root_one_side.elim (one B b4') (one C c4')
  have credit9 : 1≤(F.filter (fun A => A.card=9)).card := by
    apply card_pos.mpr
    have h := card_union_add_card_inter B C
    rw [ov,card_singleton,b5,c5] at h
    exact ⟨B∪C,mem_filter.mpr ⟨hu _ bF _ cF,by omega⟩⟩
  have avoid (r : ℕ) (A D : Finset V) (p : A∈O r) (q : D∈O r) :
      (A∪D).card≠5 := by
    obtain ⟨aF,_,aOut⟩ := mem_filter.mp p
    obtain ⟨dF,_,_⟩ := mem_filter.mp q
    intro w
    rcases cls _ (hu _ aF _ dF) w with h|h
    · exact aOut (Or.inl (h ▸ subset_union_left))
    · exact aOut (Or.inr (h ▸ subset_union_left))
  have parity (A D : Finset V) (p : A∈O 3) (q : D∈F) (d3 : D.card=3)
      (ne : A≠D) : (A∩D).card % 2 = 0 := by
    obtain ⟨aF,a3,aOut⟩ := mem_filter.mp p
    have no : (A∪D).card≠5 := by
      intro w
      rcases cls _ (hu _ aF _ q) w with t|t
      · exact aOut (Or.inl (t ▸ subset_union_left))
      · exact aOut (Or.inr (t ▸ subset_union_left))
    have k := proper_inter_card (a3.trans d3.symm) ne
    have t := card_union_add_card_inter A D
    omega
  have trip : (O 3).card ≤ 11 := by
    have b := card_of_odd_even_intersections_le U (O 3)
      (fun A hA => hsub _ (mem_filter.mp hA).1)
      (fun A hA => by rw [(mem_filter.mp hA).2.1])
      (by
        intro A aO D dO ne
        exact parity A D aO (mem_filter.mp dO).1 (mem_filter.mp dO).2.1 ne)
    rwa [u11] at b
  have trip_plus (A : Finset V) (aF : A∈F) (a3 : A.card=3) (side : A⊆B∨A⊆C) :
      (O 3).card≤10 := by
    have hA : A∉O 3 := fun w => (mem_filter.mp w).2.2 side
    have b := card_of_odd_even_intersections_le U (insert A (O 3))
      (by
        intro X hX
        rcases mem_insert.mp hX with rfl|w
        · exact hsub _ aF
        · exact hsub _ (mem_filter.mp w).1)
      (by
        intro X hX
        rcases mem_insert.mp hX with rfl|w
        · rw [a3]
        · rw [(mem_filter.mp w).2.1])
      (by
        intro X hX Y hY ne
        rcases mem_insert.mp hX with rfl|wx
        · rcases mem_insert.mp hY with rfl|wy
          · exact (ne rfl).elim
          · rw [inter_comm]
            exact parity Y X wy aF a3 ne.symm
        · rcases mem_insert.mp hY with rfl|wy
          · exact parity X Y wx aF a3 ne
          · exact parity X Y wx (mem_filter.mp wy).1 (mem_filter.mp wy).2.1 ne)
    rw [u11,card_insert_of_notMem hA] at b
    omega
  have pack (A : Finset V) (aO : A∈O 4) (D : Finset V) (dO : D∈O 4) (ne : A≠D) :
      (A∩D).card≤2 := by
    have a4 := (mem_filter.mp aO).2.1
    have d4 := (mem_filter.mp dO).2.1
    have k := proper_inter_card (a4.trans d4.symm) ne
    have t := card_union_add_card_inter A D
    have none := avoid 4 A D aO dO
    omega
  have bq := quartic_packing_credit (O 4) U
    (fun A hA => hsub _ (mem_filter.mp hA).1)
    (fun A hA => (mem_filter.mp hA).2.1) pack
  rw [u11,show Nat.choose 11 3=165 by decide] at bq
  have big := quartic_sharp_upper_unions_credit F (O 4) U
    (fun _ hA => (mem_filter.mp hA).1) u11
    (fun A hA => hsub A (mem_filter.mp hA).1)
    (fun A hA => (mem_filter.mp hA).2.1) pack hu
  have qz : (I 4 true).card≤10 := by
    have sub : I 4 true⊆B.powersetCard 4∪C.powersetCard 4 := by
      intro A a
      obtain ⟨_,sz,side,_⟩ := mem_filter.mp a
      exact mem_union.mpr (side.imp (fun l => mem_powersetCard.mpr ⟨l,sz⟩)
        (fun r => mem_powersetCard.mpr ⟨r,sz⟩))
    have k := (card_le_card sub).trans (card_union_le _ _)
    rw [card_powersetCard,card_powersetCard,b5,c5] at k
    exact k
  have few : (F.filter (fun A => A.card=5)).card ≤ 2 := by
    rw [two]
    exact card_le_two
  have t3 := upper 3
  have t4 := upper 4
  apply cardinalityWeighted_eleven_rank_credit F U htop u11 hsub hmin
  by_cases q : (O 4).card≤36
  · by_cases h : ∃ A∈F, A.card=3 ∧ (A⊆B∨A⊆C)
    · obtain ⟨A,aF,a3,s⟩ := h
      have better := trip_plus A aF a3 s
      omega
    · have iz (e : Bool) : (I 3 e).card=0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro A aI
        obtain ⟨aF,a3,s,_⟩ := mem_filter.mp aI
        exact h ⟨A,aF,a3,s⟩
      have i0 := iz false
      have i1 := iz true
      omega
  · have strong : 666≤(O 4).card*((O 4).card-19) :=
      Nat.mul_le_mul (show 37≤(O 4).card by omega) (show 18≤(O 4).card-19 by omega)
    omega

#print axioms cardinalityWeighted_eleven_ten_coatoms_overlap_two_fives
end UnionClosedBoundary
