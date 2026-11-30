import CardinalityElevenQuarticSharpUnions
import CardinalityTriplesParity

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem proper_inter_card {A C : Finset V} (eq : A.card=C.card) (ne : A≠C) :
    (A∩C).card < A.card := by
  by_contra! h
  have a := eq_of_subset_of_card_le (inter_subset_left : A∩C⊆A) h
  have c := eq_of_subset_of_card_le (inter_subset_right : A∩C⊆C) (eq ▸ h)
  exact ne (a.symm.trans c)

def insideQuintic (F : Finset (Finset V)) (A : Finset V) : Prop :=
  ∃ B∈F, B.card=5 ∧ A⊆B
 
instance (F : Finset (Finset V)) (A : Finset V) : Decidable (insideQuintic F A) := by
  unfold insideQuintic
  infer_instance

/-- Outside the quintics, triple parity and quartic packing give a
fixed score loss. Sharper upper-union counts pay for extra quartics. -/
theorem eleven_outer_quintic_budget
    (F : Finset (Finset V)) (U : Finset V) (u11 : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F) :
    let O := fun r => F.filter (fun A => A.card=r ∧ ¬insideQuintic F A)
    let H := 8*(F.filter (fun A => A.card=7)).card+14*(F.filter (fun A => A.card=8)).card
    23*(O 3).card+19*(O 4).card≤614+H ∧
      ((∃ A∈F, A.card=3 ∧ insideQuintic F A) → 23*(O 3).card+19*(O 4).card≤591+H) := by
  classical
  dsimp only
  let inside (A : Finset V) := insideQuintic F A
  let O (r : ℕ) := F.filter (fun A => A.card=r ∧ ¬inside A)
  have avoid (r : ℕ) (A D : Finset V) (p : A∈O r) (q : D∈O r) :
      (A∪D).card≠5 := by
    obtain ⟨aF,_,aOut⟩ := mem_filter.mp p
    obtain ⟨dF,_,_⟩ := mem_filter.mp q
    intro w
    exact aOut ⟨A∪D,hu _ aF _ dF,w,subset_union_left⟩
  have parity (A D : Finset V) (p : A∈O 3) (q : D∈F) (d3 : D.card=3)
      (ne : A≠D) : (A∩D).card % 2 = 0 := by
    obtain ⟨aF,a3,aOut⟩ := mem_filter.mp p
    have no : (A∪D).card≠5 := by
      intro w
      exact aOut ⟨A∪D,hu _ aF _ q,w,subset_union_left⟩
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
  constructor
  · change 23*(O 3).card+19*(O 4).card≤_
    omega
  · rintro ⟨A,aF,a3,side⟩
    have x := trip_plus A aF a3 side
    change 23*(O 3).card+19*(O 4).card≤_
    omega

#print axioms eleven_outer_quintic_budget
end UnionClosedBoundary
