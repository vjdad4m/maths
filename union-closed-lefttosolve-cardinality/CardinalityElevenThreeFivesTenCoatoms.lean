import CardinalityElevenThreeFiveFixedBudget
import CardinalityElevenThreeFiveFixedAtlas
import CardinalityElevenQuarticSharpUnions
import CardinalityElevenRankCredit
import CardinalityElevenQuarticPacking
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

/-- The three ordered quintics can be packed in seven Venn regions.
Exact local credits then handle all configurations. -/
private theorem cardinalityWeighted_eleven_ten_coatoms_three_fives_ordered
    (F : Finset (Finset V)) (U A B C : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ X∈F, X⊆U) (hu : ∀ X∈F, ∀ D∈F, X∪D∈F)
    (all : 10≤(F.filter (fun X => X.card=10)).card)
    (few : (F.filter (fun X => X.card=5)).card≤3)
    (aF : A∈F) (bF : B∈F) (cF : C∈F)
    (a5 : A.card=5) (b5 : B.card=5) (c5 : C.card=5) (bc : B≠C)
    (ab_ac : (A∩B).card≤(A∩C).card) (ac_bc : (A∩C).card≤(B∩C).card)
    (cls : ∀ X∈F, X.card=5 → X=A∨X=B∨X=C) :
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
  let inside (D : Finset V) := D⊆A∨D⊆B∨D⊆C
  let I (r : ℕ) := F.filter fun A => A.card=r ∧ inside A
  let O (r : ℕ) := F.filter fun A => A.card=r ∧ ¬inside A
  have sep (r : ℕ) : F.filter (fun A => A.card=r) = I r∪O r := by
    ext A
    simp only [I, O, mem_filter, mem_union]
    tauto
  have upper (r : ℕ) : (F.filter (fun A => A.card=r)).card ≤ (I r).card+(O r).card := by
    rw [sep r]
    exact card_union_le _ _
  have combined : 23*(I 3).card+19*(I 4).card ≤
      376+(F.filter (fun X => X.card=6)).card+9*(F.filter (fun X => X.card=7)).card+
      23*(F.filter (fun X => X.card=8)).card+61*(F.filter (fun X => X.card=9)).card :=
    FiniteMask.three_five_inner_budget_376 FiniteMask.triExactAtlas_cert F U A B C u11 hsub hu aF bF cF a5 b5 c5 bc ab_ac ac_bc cls
  have avoid (r : ℕ) (A D : Finset V) (p : A∈O r) (q : D∈O r) :
      (A∪D).card≠5 := by
    obtain ⟨aF,_,aOut⟩ := mem_filter.mp p
    obtain ⟨dF,_,_⟩ := mem_filter.mp q
    intro w
    rcases cls _ (hu _ aF _ dF) w with h|h|h
    · exact aOut (Or.inl (h ▸ subset_union_left))
    · exact aOut (Or.inr (Or.inl (h ▸ subset_union_left)))
    · exact aOut (Or.inr (Or.inr (h ▸ subset_union_left)))
  have parity (A D : Finset V) (p : A∈O 3) (q : D∈F) (d3 : D.card=3)
      (ne : A≠D) : (A∩D).card % 2 = 0 := by
    obtain ⟨aF,a3,aOut⟩ := mem_filter.mp p
    have no : (A∪D).card≠5 := by
      intro w
      rcases cls _ (hu _ aF _ q) w with t|t|t
      · exact aOut (Or.inl (t ▸ subset_union_left))
      · exact aOut (Or.inr (Or.inl (t ▸ subset_union_left)))
      · exact aOut (Or.inr (Or.inr (t ▸ subset_union_left)))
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
  have trip_plus (A : Finset V) (aF : A∈F) (a3 : A.card=3) (side : inside A) :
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
  have many := quartic_sharp_upper_unions_credit F (O 4) U
    (fun A aO => (mem_filter.mp aO).1) u11
    (fun A aO => hsub _ (mem_filter.mp aO).1)
    (fun A aO => (mem_filter.mp aO).2.1) pack hu
  have money : 19*(O 4).card≤361+8*(F.filter (fun A => A.card=7)).card+
      14*(F.filter (fun A => A.card=8)).card := by
    by_cases h : (O 4).card≤19
    · omega
    · have low : 20*((O 4).card-19)≤(O 4).card*((O 4).card-19) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  have q15 : (I 4).card≤15 := by
    have sub : I 4⊆A.powersetCard 4∪B.powersetCard 4∪C.powersetCard 4 := by
      intro X h
      obtain ⟨_,x4,k⟩ := mem_filter.mp h
      rcases k with s|s|s
      · exact mem_union_left _ (mem_union_left _ (mem_powersetCard.mpr ⟨s,x4⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_powersetCard.mpr ⟨s,x4⟩))
      · exact mem_union_right _ (mem_powersetCard.mpr ⟨s,x4⟩)
    have h := card_le_card sub
    have a := card_union_le (A.powersetCard 4) (B.powersetCard 4)
    have b := card_union_le (A.powersetCard 4∪B.powersetCard 4) (C.powersetCard 4)
    rw [card_powersetCard,card_powersetCard,a5,b5] at a
    rw [card_powersetCard,c5] at b
    have k : Nat.choose 5 4=5 := by decide
    omega
  have t3 := upper 3
  have t4 := upper 4
  apply cardinalityWeighted_eleven_rank_credit F U htop u11 hsub hmin
  by_cases non : (I 3).Nonempty
  · obtain ⟨X,x⟩ := non
    obtain ⟨xF,x3,k⟩ := mem_filter.mp x
    have out := trip_plus X xF x3 k
    omega
  · have z : (I 3).card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp non)
    omega

/-- At least ten coatoms and exactly three quintic members suffice on
eleven points, irrespective of the intersections of those members. -/
theorem cardinalityWeighted_eleven_ten_coatoms_three_fives
    (F : Finset (Finset V)) (U A B C : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ X∈F, X⊆U) (hu : ∀ X∈F, ∀ D∈F, X∪D∈F)
    (all : 10≤(F.filter (fun X => X.card=10)).card)
    (three : F.filter (fun X => X.card=5) = {A,B,C})
    (ab : A≠B) (ac : A≠C) (bc : B≠C) :
    ∃ x : V, (∑ X ∈ F.filter (fun X => x∉X), (X.card+1))≤
      ∑ X ∈ F.filter (fun X => x∈X), X.card := by
  classical
  have a : A∈F.filter (fun X => X.card=5) := by rw [three]; simp
  have b : B∈F.filter (fun X => X.card=5) := by rw [three]; simp
  have c : C∈F.filter (fun X => X.card=5) := by rw [three]; simp
  obtain ⟨aF,a5⟩ := mem_filter.mp a
  obtain ⟨bF,b5⟩ := mem_filter.mp b
  obtain ⟨cF,c5⟩ := mem_filter.mp c
  have cls (X : Finset V) (xF : X∈F) (x5 : X.card=5) : X=A∨X=B∨X=C := by
    have x : X∈F.filter (fun X => X.card=5) := mem_filter.mpr ⟨xF,x5⟩
    rwa [three,mem_insert,mem_insert,mem_singleton] at x
  have cap : (F.filter (fun X => X.card=5)).card≤3 := by
    rw [three]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
  have go (X Y Z : Finset V) (xF : X∈F) (yF : Y∈F) (zF : Z∈F)
      (x5 : X.card=5) (y5 : Y.card=5) (z5 : Z.card=5) (yz : Y≠Z)
      (o1 : (X∩Y).card≤(X∩Z).card) (o2 : (X∩Z).card≤(Y∩Z).card)
      (a : ∀ T∈F,T.card=5 → T=X∨T=Y∨T=Z) :=
    cardinalityWeighted_eleven_ten_coatoms_three_fives_ordered F U X Y Z htop u11 hsub hu all cap
      xF yF zF x5 y5 z5 yz o1 o2 a
  by_cases xy : (A∩B).card≤(A∩C).card
  · by_cases yz : (A∩C).card≤(B∩C).card
    · exact go A B C aF bF cF a5 b5 c5 bc xy yz cls
    · by_cases xz : (A∩B).card≤(B∩C).card
      · exact go B A C bF aF cF b5 a5 c5 ac (by simpa [inter_comm B A] using xz)
          (by omega) (fun T tF t5 => by have s := cls T tF t5; tauto)
      · exact go B C A bF cF aF b5 c5 a5 ac.symm
          (by rw [inter_comm B A]; omega) (by rw [inter_comm B A,inter_comm C A]; exact xy)
          (fun T tF t5 => by have s := cls T tF t5; tauto)
  · by_cases xz : (A∩B).card≤(B∩C).card
    · exact go A C B aF cF bF a5 c5 b5 bc.symm (by omega)
        (by simpa [inter_comm C B] using xz) (fun T tF t5 => by have s := cls T tF t5; tauto)
    · by_cases yz : (A∩C).card≤(B∩C).card
      · exact go C A B cF aF bF c5 a5 b5 ab
          (by rw [inter_comm C A,inter_comm C B]; exact yz) (by rw [inter_comm C B]; omega)
          (fun T tF t5 => by have s := cls T tF t5; tauto)
      · exact go C B A cF bF aF c5 b5 a5 ab.symm
          (by rw [inter_comm C B,inter_comm C A]; omega)
          (by rw [inter_comm C A,inter_comm B A]; omega)
          (fun T tF t5 => by have s := cls T tF t5; tauto)

#print axioms cardinalityWeighted_eleven_ten_coatoms_three_fives
end UnionClosedBoundary
