import CardinalityTenStrongDispatch
import CardinalityTenStrongOrbitCert501

namespace UnionClosedBoundary
open Finset FiniteMask
open NineMask (omissionShapeChoices_complete shapeSize_ge_length)
variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem noFiveAssumptions :
    ∀ p∈lpAssumes501_1, rank 10 p.1 = 5 ∧ p.2 = false := by decide +kernel

/-- The ten-point case in which all nine-element members are present and
there is no five-element member. Uses the common-union clique verifier. -/
theorem cardinalityWeighted_ten_all_coatoms_no_five
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hcount : (F.filter (fun A => A.card=9)).card=10)
    (noFive : ∀ A∈F, A.card≠5) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A∈F) (hn : A.Nonempty) : 3≤A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  obtain ⟨E⟩ := encode_finite_omission_shape 10 (by decide) F U htop u10 hsub hu
  have len : E.shape.length≤10 := (shapeSize_ge_length _ E.pos).trans_eq E.size
  have mem := omissionShapeChoices_complete E.shape 10 10 0 E.size len E.pos E.order (by simp)
  have hc := (tenCoatoms_card_of_encoding E hsub).trans hcount
  have he : E.shape = tenStrongOrbitShape501 := allCoatoms_shape _ mem hc
  by_contra! bad
  have neg (x : V) : score F x < 0 := lt_of_not_ge (fun z =>
    (not_le_of_gt (bad x)) ((score_nonneg_iff F x).mp z))
  refine strongShapeUnsat_sound F U hsub hu hmin _ _ neg tenStrongOrbitProof501 E he ?_
  intro a b ab
  obtain ⟨h5,rfl⟩ := noFiveAssumptions (a,b) ab
  apply if_neg
  intro x
  obtain ⟨A,hA,ha⟩ := mem_image.mp x
  have rankA : rank 10 (E.f A) = A.card := E.rank _ (hsub _ hA)
  rw [ha,h5] at rankA
  exact noFive A hA rankA.symm

#print axioms cardinalityWeighted_ten_all_coatoms_no_five
end UnionClosedBoundary
