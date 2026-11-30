import CardinalityNineOmissionShapeEnumeration
import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape omissionShapeChoices omissionShapeChoices_complete shapeSize_ge_length)
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 45000
set_option maxHeartbeats 12000000

/-- Omission profiles for eleven points and a fixed number of ten-element members. -/
def elevenBoardsWithCoatoms (k : ℕ) : List OmissionShape :=
  (omissionShapeChoices 11 11 0).filter (fun s => (shapeCoatoms 11 s).toFinset.card = k)

theorem elevenSixBoards_count : (elevenBoardsWithCoatoms 6).length = 24 := by decide +kernel

theorem eleven_in_atlas {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (k : ℕ) (count : (F.filter (fun A => A.card=10)).card=k) :
    E.shape ∈ elevenBoardsWithCoatoms k := by
  classical
  have fil : F.filter (fun A => A.card+1=11) = F.filter (fun A => A.card=10) := by
    ext A
    simp only [mem_filter, show ∀ k : Nat, k+1=11 ↔ k=10 from by intro k; omega]
  have eq : (shapeCoatoms 11 E.shape).toFinset = (F.filter (fun A => A.card=10)).image E.f := by
    ext a
    rw [List.mem_toFinset, E.octic, fil]
  have cnt : (shapeCoatoms 11 E.shape).toFinset.card=k := by
    rw [eq,card_image_of_injOn (fun _ a _ b e =>
      E.inj _ (hsub _ (mem_filter.mp a).1) _ (hsub _ (mem_filter.mp b).1) e)]
    exact count
  have len : E.shape.length≤11 := (shapeSize_ge_length _ E.pos).trans_eq E.size
  apply List.mem_filter.mpr
  exact ⟨omissionShapeChoices_complete E.shape 11 11 0 E.size len E.pos E.order (by simp), by simpa⟩

/-- Discharge all concrete families from an omission-profile solver; a
singleton or two-element member is handled without using a profile. -/
theorem cardinalityWeighted_eleven_by_profiles
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (k : ℕ) (count : (F.filter (fun A => A.card=10)).card=k)
    (solve : ∀ E : OmissionShapeEncoding 11 F U, E.shape ∈ elevenBoardsWithCoatoms k →
      (∀ A∈F, A.Nonempty → 3≤A.card) →
      ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
        ∑ A∈F.filter (fun A => y∈A), A.card) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card≤2
  · obtain ⟨A,aF,aN,a2⟩ := hsmall
    have pos := card_pos.mpr aN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a aF (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab aF hu
  obtain ⟨E⟩ := encode_finite_omission_shape 11 (by decide) F U htop hU hsub hu
  apply solve E (eleven_in_atlas E hsub k count)
  intro A aF aN
  by_contra! h
  exact hsmall ⟨A,aF,aN,by omega⟩

#print axioms elevenSixBoards_count
#print axioms cardinalityWeighted_eleven_by_profiles
end UnionClosedBoundary.FiniteMask
