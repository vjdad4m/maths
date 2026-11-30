import CardinalityElevenInnerFiveCover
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

/-- With at least ten coatoms, the exact two-quintic case holds when
the two quintics intersect in two or more points. -/
theorem cardinalityWeighted_eleven_ten_coatoms_large_overlap_two_fives
    (F : Finset (Finset V)) (U B C : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ D∈F, A∪D∈F)
    (all : 10≤(F.filter (fun A => A.card=10)).card)
    (two : F.filter (fun A => A.card=5) = {B,C})
    (ov : (B∩C).card=2∨(B∩C).card=3∨(B∩C).card=4) :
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
  let I (r : ℕ) := F.filter fun A => A.card=r ∧ (A⊆B ∨ A⊆C)
  let O (r : ℕ) := F.filter fun A => A.card=r ∧ ¬(A⊆B ∨ A⊆C)
  have sep (r : ℕ) : F.filter (fun A => A.card=r) = I r∪O r := by
    ext A
    simp only [I, O, mem_filter, mem_union]
    tauto
  have upper (r : ℕ) : (F.filter (fun A => A.card=r)).card ≤ (I r).card+(O r).card := by
    rw [sep r]
    exact card_union_le _ _
  have combined : (I 3).card+(I 4).card≤(if (B∩C).card=2 then 18 else 15) := by
    have p := pair_five_inside_le_eighteen F U B C u11 hsub hu bF cF b5 c5 ov cls
    have e : F.filter (fun A => (A.card=3∨A.card=4) ∧ (A⊆B∨A⊆C))=I 3∪I 4 := by
      ext A
      simp only [I,mem_filter,mem_union]
      tauto
    have d : Disjoint (I 3) (I 4) := by
      apply disjoint_left.mpr
      intro A a d
      have h := (mem_filter.mp a).2.1
      have k := (mem_filter.mp d).2.1
      omega
    rwa [e,card_union_of_disjoint d] at p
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
  have many := quartic_sharp_upper_unions_credit F (O 4) U
    (fun A aO => (mem_filter.mp aO).1) u11
    (fun A aO => hsub _ (mem_filter.mp aO).1)
    (fun A aO => (mem_filter.mp aO).2.1) pack hu
  have money : 19*(O 4).card≤361+17*(F.filter (fun A => A.card=7)).card+
      37*(F.filter (fun A => A.card=8)).card := by
    by_cases h : (O 4).card≤19
    · omega
    · have low : 20*((O 4).card-19)≤(O 4).card*((O 4).card-19) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  have bonus (h : (B∩C).card=2) : 19*(O 4).card+27≤361+17*(F.filter (fun A => A.card=7)).card+
      37*(F.filter (fun A => A.card=8)).card := by
    have x : 1≤(F.filter (fun A => A.card=8)).card := by
      apply card_pos.mpr
      have c := card_union_add_card_inter B C
      exact ⟨B∪C,mem_filter.mpr ⟨hu _ bF _ cF,by omega⟩⟩
    by_cases h : (O 4).card≤19
    · omega
    · have low : 20*((O 4).card-19)≤(O 4).card*((O 4).card-19) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  have few : (F.filter (fun A => A.card=5)).card ≤ 2 := by
    rw [two]
    exact card_le_two
  have t3 := upper 3
  have t4 := upper 4
  apply cardinalityWeighted_eleven_rank_credit F U htop u11 hsub hmin
  by_cases k : (B∩C).card=2
  · rw [if_pos k] at combined
    have b := bonus k
    by_cases non : (I 3).Nonempty
    · obtain ⟨A,a⟩ := non
      obtain ⟨aF,a3,as⟩ := mem_filter.mp a
      have out := trip_plus A aF a3 as
      omega
    · have z : (I 3).card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp non)
      omega
  · rw [if_neg k] at combined
    omega

#print axioms cardinalityWeighted_eleven_ten_coatoms_large_overlap_two_fives
end UnionClosedBoundary
