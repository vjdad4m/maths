import CardinalitySevenUpperTotal
import CardinalityFiniteOmissionLPSemantics

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

def sevenLargeShape : OmissionShape := [(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,4)]
def sevenLargeIndex (i : ℕ) : Fin 11 :=
  ⟨i%6,(Nat.mod_lt _ (by decide : 0<6)).trans (by decide)⟩

private theorem sevenLargeMask_check : ∀ a : Fin 2048, allowsShape 11 sevenLargeShape a.val=true →
    a.val.testBit 6=true → a.val=1984+a.val%64 := by decide +kernel

private theorem sevenLarge_high : ∀ a : Fin 64, 5≤(decode 6 a.val).card →
    1984+a.val∈shapeKnown 11 sevenLargeShape ∧ (1984+a.val).testBit 6=true ∧
    (1984+a.val)%64=a.val := by decide +kernel

private theorem sevenLarge_weight : ∀ a : Fin 64,
    (∑ i∈range 6, singletonMaskScore (sevenLargeIndex i) (1984+a.val)) =
    sevenUpperRankWeight (decode 6 a.val).card := by decide +kernel

def sevenLargeMasks (F : Finset (Finset V)) (f : Finset V → ℕ) : Finset ℕ :=
  (F.image f).filter (fun m => m.testBit 6=true)

def sevenLargeFootprints (F : Finset (Finset V)) (f : Finset V → ℕ) : Finset (Finset (Fin 6)) :=
  (sevenLargeMasks F f).image (fun a => decode 6 (a%64))

/-- The exact upper score bound, transported back to the original
eleven-point seven-coatom shape. -/
theorem sevenLarge_quotient_model
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (sh : E.shape=sevenLargeShape) :
    let S := sevenLargeFootprints F E.f
    (∀ A∈S, ∀ B∈S, A∪B∈S) ∧
    (∀ A : Finset (Fin 6), 5≤A.card → A∈S) ∧
    ((∑ i∈range 6, ∑ a∈sevenLargeMasks F E.f, singletonMaskScore (sevenLargeIndex i) a) =
      ∑ A∈S, sevenUpperRankWeight A.card) := by
  classical
  let M := sevenLargeMasks F E.f
  let q (a : ℕ) := decode 6 (a%64)
  let S := sevenLargeFootprints F E.f
  have lift (a : ℕ) (h : a∈M) : a=1984+a%64 := by
    obtain ⟨im,a6⟩ := mem_filter.mp h
    obtain ⟨A,aF,rfl⟩ := mem_image.mp im
    have al : allowsShape 11 sevenLargeShape (E.f A)=true := sh ▸ E.allowed A aF
    exact sevenLargeMask_check ⟨E.f A,E.bound A⟩ al a6
  have mclosed (a : ℕ) (ha : a∈M) (b : ℕ) (hb : b∈M) : a|||b∈M := by
    obtain ⟨ai,a6⟩ := mem_filter.mp ha
    obtain ⟨bi,_⟩ := mem_filter.mp hb
    obtain ⟨A,aF,rfl⟩ := mem_image.mp ai
    obtain ⟨B,bF,rfl⟩ := mem_image.mp bi
    exact mem_filter.mpr ⟨E.join A B ▸ mem_image_of_mem _ (hu _ aF _ bF),by
      simp [Nat.testBit_or,a6]⟩
  have close (A : Finset (Fin 6)) (aS : A∈S) (B : Finset (Fin 6)) (bS : B∈S) :
      A∪B∈S := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp aS
    obtain ⟨b,hb,rfl⟩ := mem_image.mp bS
    refine mem_image.mpr ⟨a|||b,mclosed a ha b hb,?_⟩
    change decode 6 ((a|||b)%2^6)=decode 6 (a%2^6)∪decode 6 (b%2^6)
    rw [Nat.or_mod_two_pow,decode_union]
  have high (B : Finset (Fin 6)) (_ : B⊆univ) (b5 : 5≤B.card) : B∈S := by
    have v := code_lt B
    have e := sevenLarge_high ⟨code B,v⟩ (by simpa only [decode_code] using b5)
    obtain ⟨k,t,r⟩ := e
    have k' : 1984+code B∈shapeKnown 11 E.shape := sh.symm ▸ k
    have image : 1984+code B∈F.image E.f := E.known (List.mem_toFinset.mpr k')
    refine mem_image.mpr ⟨1984+code B,mem_filter.mpr ⟨image,t⟩,?_⟩
    rw [show (1984+code B)%64=code B from r,decode_code]
  have inj : Set.InjOn q M := by
    intro a am b bm same
    have raw := congrArg code same
    change code (decode 6 (a%64))=code (decode 6 (b%64)) at raw
    have la : a%64<2^6 := Nat.mod_lt a (by decide)
    have lb : b%64<2^6 := Nat.mod_lt b (by decide)
    rw [code_decode 6 (a%64) la,code_decode 6 (b%64) lb] at raw
    exact (lift a am).trans ((congrArg (fun x => 1984+x) raw).trans (lift b bm).symm)
  have total : (∑ i∈range 6, ∑ a∈M, singletonMaskScore (sevenLargeIndex i) a) =
      ∑ B∈S, sevenUpperRankWeight B.card := by
    rw [sum_comm,show S=M.image q by rfl,sum_image inj]
    apply sum_congr rfl
    intro a am
    have r := sevenLarge_weight ⟨a%64,Nat.mod_lt _ (by decide)⟩
    have e := congrArg (fun n => ∑ i∈range 6, singletonMaskScore (sevenLargeIndex i) n) (lift a am)
    exact e.trans r
  exact ⟨close,fun B h => high _ (subset_univ _) h,total⟩

theorem eleven_seven_large_total_lower
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (sh : E.shape=sevenLargeShape) :
    let W := ∑ i∈range 6, ∑ a∈sevenLargeMasks F E.f, singletonMaskScore (sevenLargeIndex i) a
    let S := sevenLargeFootprints F E.f
    (-11:ℤ)≤W ∧ (W<0 →
      (missingUpperRank S univ 1).card=1 ∧
      (missingUpperRank S univ 4).card=10 ∧
      (missingUpperRank S univ 0).card=0) := by
  let S := sevenLargeFootprints F E.f
  obtain ⟨cl,hi,eq⟩ := sevenLarge_quotient_model E hu sh
  change ((-11:ℤ)≤(∑ i∈range 6, ∑ a∈sevenLargeMasks F E.f,singletonMaskScore (sevenLargeIndex i) a)) ∧ _
  rw [eq]
  exact sevenUpper_total_lower S univ (by simp) (fun B _ => subset_univ B) cl (fun B _ h => hi B h)

#print axioms sevenLarge_quotient_model
#print axioms eleven_seven_large_total_lower
end UnionClosedBoundary.FiniteMask
