import CardinalityElevenCanonicalEncoding
import CardinalityElevenOnlyDisjointFives

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000

private theorem fixed_audit : ∀ p∈cardinalityElevenOnlyDisjointFivesFix0,
    p=(7,true) ∨ p=(25,true) ∨
      (p.2=false ∧ overlapFiveDisjoint p.1=true ∧ (rank 11 p.1=3 ∨ rank 11 p.1=4)) := by
  decide +kernel

private theorem disjoint_audit : ∀ a : Fin 2048,overlapFiveDisjoint a.val=true →
    Disjoint (decode 11 a.val) overlapFiveMask := by
  decide +kernel

/-- In the normalized overlapping-triples case, an eleven-point family
with all coatoms and no disjoint triple or quartet has a witness. The
three required disjoint fives can be chosen in any exterior orbit. -/
theorem cardinalityWeighted_eleven_overlap_only_fives
    (F : Finset (Finset (Fin 11))) (top : (univ:Finset (Fin 11))∈F)
    (co : ∀ A : Finset (Fin 11),A.card=10 → A∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (left : overlapLeft.map overlapFiveEmbed∈F)
    (right : overlapRight.map overlapFiveEmbed∈F)
    (no34 : ∀ A∈F,Disjoint A overlapFiveMask → A.card≠3 ∧ A.card≠4) :
    ∃ x : Fin 11, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  by_cases small : ∃ A∈F, A.Nonempty ∧ A.card≤2
  · obtain ⟨A,aF,aN,a2⟩ := small
    have pos := card_pos.mpr aN
    rcases (show A.card=1 ∨ A.card=2 by omega) with one|two
    · obtain ⟨a,rfl⟩ := card_eq_one.mp one
      apply cardinalityWeighted_toggle F {a} a aF (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
      exact cardinalityWeighted_of_pair F ab aF hu
  have hmin (A : Finset (Fin 11)) (aF : A∈F) (aN : A.Nonempty) : 3≤A.card := by
    by_contra! low
    exact small ⟨A,aF,aN,by omega⟩
  by_contra! fail
  have neg (x : Fin 11) : score F x<0 := lt_of_not_ge
    (fun h => not_le_of_gt (fail x) ((score_nonneg_iff F x).mp h))
  let E := elevenCanonicalEncoding F top co
  refine denseShapeUnsat_sound F univ (fun _ _ => subset_univ _) hu hmin _ _ neg
    cardinalityElevenOnlyDisjointFivesNode0 E rfl ?_
  intro a b h
  rcases fixed_audit (a,b) h with eq|eq|⟨no,d,z⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine if_pos (mem_image.mpr ⟨overlapLeft.map overlapFiveEmbed,left,?_⟩)
    change code (overlapLeft.map overlapFiveEmbed)=7
    rw [←show decode 11 7=overlapLeft.map overlapFiveEmbed by decide,code_decode _ _ (by decide)]
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine if_pos (mem_image.mpr ⟨overlapRight.map overlapFiveEmbed,right,?_⟩)
    change code (overlapRight.map overlapFiveEmbed)=25
    rw [←show decode 11 25=overlapRight.map overlapFiveEmbed by decide,code_decode _ _ (by decide)]
  change b=false at no
  subst b
  refine if_neg ?_
  intro this
  obtain ⟨A,aF,e⟩ := mem_image.mp this
  change code A=a at e
  subst a
  have ad := disjoint_audit ⟨code A,code_lt A⟩ d
  rw [decode_code] at ad
  have out := no34 A aF ad
  change (decode 11 (code A)).card=3 ∨ (decode 11 (code A)).card=4 at z
  rw [decode_code] at z
  exact z.elim out.1 out.2

#print axioms cardinalityWeighted_eleven_overlap_only_fives
end UnionClosedBoundary.FiniteMask
