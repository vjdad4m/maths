import CardinalitySevenExceptionCert0
import CardinalitySevenExceptionCert1
import CardinalitySevenExceptionCert2
import CardinalitySevenExceptionCert3
import CardinalitySevenExceptionCert4
import CardinalitySevenExceptionCert5

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

private theorem sevenQuoteBits : ∀ m : Fin 64, ((1984+m.val).testBit 6=true) ∧
    (1984+m.val)%64=m.val := by decide +kernel

private theorem sevenAllowedTopBits : ∀ m : Fin 2048, allowsShape 11 sevenLargeShape m.val=true →
    m.val.testBit 6=true → m.val=1984+m.val%64 := by decide +kernel

private def sevenExceptionProof (i : Fin 6) :
    LPProof 11 sevenLargeShape (shapeKnown 11 sevenLargeShape) (sevenExceptionFixed i) :=
  if h : i=0 then h.symm ▸ sevenExceptionCert0
  else if h : i=1 then h.symm ▸ sevenExceptionCert1
  else if h : i=2 then h.symm ▸ sevenExceptionCert2
  else if h : i=3 then h.symm ▸ sevenExceptionCert3
  else if h : i=4 then h.symm ▸ sevenExceptionCert4
  else (show i=5 by omega).symm ▸ sevenExceptionCert5

/-- The only negative-total upper footprint in the seven-coatom
large block is itself ruled out by an exact full-family certificate. -/
theorem cardinalityWeighted_eleven_seven_large_negative_total
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F,A⊆U)
    (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card)
    (sh : E.shape=sevenLargeShape)
    (negative : (∑ i∈range 6, ∑ a∈sevenLargeMasks F E.f,
      singletonMaskScore (sevenLargeIndex i) a)<0) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  let S := sevenLargeFootprints F E.f
  obtain ⟨cl,hi,total⟩ := sevenLarge_quotient_model E hu sh
  have negW : (∑ A∈S, sevenUpperRankWeight A.card)<0 := total ▸ negative
  obtain ⟨i,_,exactShape⟩ :=
    sevenUpper_negative_exact S (univ : Finset (Fin 6)) (by simp)
      (fun B _ => subset_univ B) cl (fun B _ h => hi B h) negW
  have real (m : ℕ) (ml : m<64) : 1984+m∈F.image E.f ↔ decode 6 m∈S := by
    obtain ⟨oneBit,piece⟩ := sevenQuoteBits ⟨m,ml⟩
    change (1984+m).testBit 6=true at oneBit
    change (1984+m)%64=m at piece
    constructor
    · intro a
      exact mem_image.mpr ⟨1984+m,mem_filter.mpr ⟨a,oneBit⟩,congrArg (decode 6) piece⟩
    · intro p
      obtain ⟨a,mem,eq⟩ := mem_image.mp p
      obtain ⟨aI,a6⟩ := mem_filter.mp mem
      have flat : decode 6 (a%64)=decode 6 m := eq
      have v : a%64<2^6 := Nat.mod_lt a (by decide)
      have w : m<2^6 := ml
      have vals := congrArg code flat
      rw [code_decode 6 (a%64) v,code_decode 6 m w] at vals
      obtain ⟨A,aF,ea⟩ := mem_image.mp aI
      have al : allowsShape 11 sevenLargeShape a=true := ea ▸ (sh ▸ E.allowed A aF)
      have ar : a<2048 := ea ▸ E.bound A
      have f : a=1984+a%64 := sevenAllowedTopBits ⟨a,ar⟩ al a6
      rw [vals] at f
      exact f ▸ aI
  have footprint (m : ℕ) : decode 6 m∈S ↔
      (!m.testBit i.val || decide (5≤(decode 6 m).card))=true := by
    have left : decode 6 m⊆univ.erase i ↔ ¬i∈decode 6 m := by
      constructor
      · exact fun e ni => (notMem_erase _ _) (e ni)
      · intro e x xD
        exact mem_erase.mpr ⟨fun eq => e (eq ▸ xD),mem_univ _⟩
    rw [exactShape]
    simp only [mem_union,mem_powerset,mem_filter,subset_univ,true_and,left]
    cases t : m.testBit i.val
    · simp [decode,t]
    · simp [decode,t]
      exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
  by_contra! bad
  have bScore (x : V) : score F x<0 :=
    lt_of_not_ge (fun h => (not_le_of_gt (bad x)) ((score_nonneg_iff F x).mp h))
  have flags : ∀ a b, (a,b)∈sevenExceptionFixed i →
      lpFamilyValue F E.f a = if b then 1 else 0 := by
    intro a b ab
    obtain ⟨m,ml,e⟩ := List.mem_map.mp ab
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have known := (real m (List.mem_range.mp ml)).trans (footprint m)
    cases q : (!m.testBit i.val || decide (5≤(decode 6 m).card))
    · have no : 1984+m∉F.image E.f := by
        intro a
        have e := known.mp a
        simp [q] at e
      simp [lpFamilyValue,no]
    · have yes : 1984+m∈F.image E.f := known.mpr (by rw [q])
      simp [lpFamilyValue,yes]
  have kn : (shapeKnown 11 sevenLargeShape).toFinset⊆F.image E.f := sh ▸ E.known
  have M := model_of_omission_family F U E hsub hu hmin _ kn bScore _ flags
  rw [sh] at M
  exact (sevenExceptionProof i).sound M

#print axioms cardinalityWeighted_eleven_seven_large_negative_total
end UnionClosedBoundary.FiniteMask
