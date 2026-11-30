import CardinalityNineOmissionShapeEnumeration
import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape omissionShapeChoices omissionShapeChoices_complete shapeSize_ge_length)
variable {V : Type*} [DecidableEq V]

/-- The complete sorted omission-shape list at any size and fixed count
of members of codimension one. -/
def finiteBoardsWithCoatoms (n k : ℕ) : List OmissionShape :=
  (omissionShapeChoices n n 0).filter (fun s => (shapeCoatoms n s).toFinset.card=k)

theorem finite_in_coatom_atlas {n : ℕ} {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding n F U) (hsub : ∀ A∈F,A⊆U)
    (k : ℕ) (count : (F.filter (fun A => A.card+1=n)).card=k) :
    E.shape∈finiteBoardsWithCoatoms n k := by
  classical
  have eq : (shapeCoatoms n E.shape).toFinset = (F.filter (fun A => A.card+1=n)).image E.f := by
    ext a
    rw [List.mem_toFinset,E.octic]
  have cnt : (shapeCoatoms n E.shape).toFinset.card=k := by
    rw [eq,card_image_of_injOn (fun _ a _ b e =>
      E.inj _ (hsub _ (mem_filter.mp a).1) _ (hsub _ (mem_filter.mp b).1) e)]
    exact count
  have len : E.shape.length≤n := (shapeSize_ge_length _ E.pos).trans_eq E.size
  apply List.mem_filter.mpr
  exact ⟨omissionShapeChoices_complete E.shape n n 0 E.size len E.pos E.order (by simp),by simpa⟩

/-- Reduce the cardinality-weighted inequality at any fixed order to
its finite omission atlas. Short members are discharged without a
certificate; only families whose nonempty members have size at least
three reach the profile solver. -/
theorem cardinalityWeighted_finite_by_profiles (n : ℕ) (n2 : 2≤n)
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (hU : U.card=n)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (k : ℕ) (count : (F.filter (fun A => A.card+1=n)).card=k)
    (solve : ∀ E : OmissionShapeEncoding n F U, E.shape∈finiteBoardsWithCoatoms n k →
      (∀ A∈F, A.Nonempty → 3≤A.card) →
      ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
        ∑ A∈F.filter (fun A => y∈A), A.card) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  by_cases small : ∃ A∈F,A.Nonempty ∧ A.card≤2
  · obtain ⟨A,aF,aN,a2⟩ := small
    have pos := card_pos.mpr aN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a aF (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab aF hu
  obtain ⟨E⟩ := encode_finite_omission_shape n n2 F U htop hU hsub hu
  apply solve E (finite_in_coatom_atlas E hsub k count)
  intro A aF aN
  by_contra! h
  exact small ⟨A,aF,aN,by omega⟩

#print axioms finite_in_coatom_atlas
#print axioms cardinalityWeighted_finite_by_profiles
end UnionClosedBoundary.FiniteMask
