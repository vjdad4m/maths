import CardinalityNinePackedResolve
import CardinalityNineNoSexticStar
import CardinalityNineNoSeven
import CardinalityNineExactlyOneSeven

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- The nine-element case with no six-set, including arbitrary numbers
of five-, seven-, and eight-element sets. -/
theorem cardinalityWeighted_nine_no_six
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (noS : ∀ A ∈ F, A.card ≠ 6) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let O := F.filter (fun A => A.card = 8)
  let E := F.filter (fun A => A.card = 7)
  by_cases e8 : O.card ≤ 1
  · exact cardinalityWeighted_nine_at_most_one_octic F U htop hU hsub hu e8
  by_cases e7 : 2 ≤ E.card
  swap
  · by_cases eq : E.card = 1
    · exact cardinalityWeighted_nine_exactly_one_seven F U htop hU hsub hu eq
    have e0 : E.card = 0 := by omega
    refine cardinalityWeighted_nine_no_seven F U htop hU hsub hu ?_
    intro A aF a7
    have m : A ∈ E := mem_filter.mpr ⟨aF,a7⟩
    rw [card_eq_zero.mp e0] at m
    exact notMem_empty _ m
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card = 1 ∨ A.card = 2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A ∈ F) (hn : A.Nonempty) : 3 ≤ A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  have o2 : 2 ≤ O.card := by omega
  by_cases pentic : ∃ P ∈ F, P.card = 5
  swap
  · exact cardinalityWeighted_nine_two_octics_no_five F U htop hU hsub hu hmin
      (fun A aF a5 => pentic ⟨A,aF,a5⟩) o2
  by_cases credit : 304 ≤ 33*E.card+55*O.card
  · exact cardinalityWeighted_nine_no_six_medium_credit F U htop hU hsub hu hmin noS o2 credit
  have o4 : O.card ≤ 4 := by omega
  have hO : O.card ∈ ([2,3,4] : List ℕ) := by simp; omega
  have capE : E.card ≤ sparseSeptCap O.card := by
    rcases (show O.card=2 ∨ O.card=3 ∨ O.card=4 by omega) with e|e|e <;>
      simp [sparseSeptCap,e] <;> omega
  obtain ⟨d,r,k,f,k64,span,cE,lim,rank,sur,join,inj,high⟩ :=
    encode_nine_seven_packed F U htop hU hsub hu o4
  change (sevenPackedEdges O.card d r k).toFinset.card = E.card at cE
  obtain ⟨key,keyMem,eq,first⟩ := packedKey_of_profile O.card r k d hO k64 span
    (by rw [cE]; exact e7) (by rw [cE]; exact capE)
  obtain ⟨R,p,perm⟩ := resolve_packed_key O.card key hO keyMem first
  rw [eq] at perm
  obtain ⟨l,s,pre,j,i,highNew⟩ := rewire_encoding F U f p _ R.H perm lim rank sur join inj high
  obtain ⟨P,pF,p5⟩ := pentic
  exact solve_packedBoard F U P pF p5 (rewireMask p ∘ f) hsub hu hmin noS
    l s pre j i R.H R.data R.check highNew

#print axioms cardinalityWeighted_nine_no_six
end UnionClosedBoundary
