import CardinalitySixUpperSymmetry
import CardinalityFiniteSingleCore

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

def sixLargeShape : OmissionShape := [(1,0),(1,0),(1,0),(1,0),(1,0),(1,5)]

private theorem sixLargeMask_check : ∀ m : Fin 2048, allowsShape 11 sixLargeShape m.val=true →
    m.val.testBit 5=true → m.val=2016+m.val%32 := by decide +kernel

private theorem sixLargeKnown : ∀ t∈sixUpperKnown,
    2016+t∈shapeKnown 11 sixLargeShape ∧ (2016+t).testBit 5=true ∧
      (2016+t)%32=t := by decide +kernel

private theorem sixLargeJoin : ∀ a b : Fin 32,
    ((2016+a.val)|||(2016+b.val)) % 32=a.val|||b.val := by decide +kernel

private def upSlot (i : Fin 5) : Fin 11 := ⟨i.val,i.isLt.trans (by decide)⟩

private theorem sixLargeScore : ∀ i : Fin 5, ∀ a : Fin 32,
    sixUpperScore i.val a.val=singletonMaskScore (upSlot i) (2016+a.val) := by
  decide +kernel

/-- The exact six-coatom large-block encoding permits at most three
negative upper-slice scores among its five optional points. -/
theorem eleven_six_large_block_no_four_negative
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (sh : E.shape=sixLargeShape)
    (z : V) (zU : z∈U) (ez : E.f {z}=2^5)
    (a b c d : Fin 5)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    ∃ i ∈ ({a,b,c,d} : Finset (Fin 5)), ∃ y∈U,
      E.f {y}=2^i.val ∧ 0≤score (F.filter (fun A => z∈A)) y := by
  classical
  let G := F.filter (fun A => z∈A)
  let codeOpt (A : Finset V) := E.f A % 32
  let S := G.image codeOpt
  have rangeA (A : Finset V) : codeOpt A < 32 := Nat.mod_lt _ (by decide)
  have H (A : Finset V) (aa : A∈F) :
      z∈A ↔ (E.f A).testBit 5=true :=
    mem_point_iff_bit E z zU 5 ez A (hsub _ aa)
  have lift (A : Finset V) (g : A∈G) : E.f A=2016+codeOpt A := by
    obtain ⟨aa,za⟩ := mem_filter.mp g
    have eq : allowsShape 11 sixLargeShape (E.f A) = true := sh ▸ E.allowed A aa
    exact sixLargeMask_check ⟨E.f A,E.bound A⟩ eq ((H A aa).mp za)
  have rangeS (q : ℕ) (h : q∈S) : q<32 := by
    obtain ⟨A,_,rfl⟩ := mem_image.mp h
    exact rangeA A
  have closed (u : ℕ) (us : u∈S) (v : ℕ) (vs : v∈S) : u|||v∈S := by
    obtain ⟨A,gA,rfl⟩ := mem_image.mp us
    obtain ⟨B,gB,rfl⟩ := mem_image.mp vs
    obtain ⟨aF,za⟩ := mem_filter.mp gA
    obtain ⟨bF,_⟩ := mem_filter.mp gB
    refine mem_image.mpr ⟨A∪B,mem_filter.mpr ⟨hu _ aF _ bF,mem_union_left _ za⟩,?_⟩
    show (E.f (A∪B))%32 = codeOpt A|||codeOpt B
    rw [E.join,lift A gA,lift B gB]
    exact sixLargeJoin ⟨codeOpt A,rangeA A⟩ ⟨codeOpt B,rangeA B⟩
  have known (t : ℕ) (tt : t∈sixUpperKnown) : t∈S := by
    obtain ⟨kk,bit,em⟩ := sixLargeKnown t tt
    have qq : 2016+t∈F.image E.f := E.known (List.mem_toFinset.mpr (sh.symm ▸ kk))
    obtain ⟨A,aa,eA⟩ := mem_image.mp qq
    refine mem_image.mpr ⟨A,mem_filter.mpr ⟨aa,(H A aa).mpr (eA.symm ▸ bit)⟩,?_⟩
    change E.f A%32=t
    rwa [eA]
  obtain ⟨i,ii,ok⟩ := sixUpper_no_four_negative S rangeS closed known a b c d ab ac ad bc bd cd
  obtain ⟨y,yU,ey⟩ := point_of_slot F U E (upSlot i)
  refine ⟨i,ii,y,yU,ey,?_⟩
  change 0≤score G y
  have cmp : (∑ q∈S, sixUpperScore i.val q)=score G y := by
    rw [show S=G.image codeOpt by rfl,sum_image (fun A aG B bG eq =>
      E.inj _ (hsub _ (mem_filter.mp aG).1) _ (hsub _ (mem_filter.mp bG).1)
        ((lift A aG).trans ((congrArg (fun a => 2016+a) eq).trans (lift B bG).symm)))]
    unfold score
    apply sum_congr rfl
    intro A gA
    have aF := (mem_filter.mp gA).1
    have b := mem_point_iff_bit E y yU (upSlot i) ey A (hsub _ aF)
    have c := sixLargeScore i ⟨codeOpt A,rangeA A⟩
    change sixUpperScore i.val (codeOpt A) = singletonMaskScore (upSlot i) (2016+codeOpt A) at c
    rw [c,←lift A gA]
    by_cases h : y∈A
    · simp [singletonMaskScore,rank,contribution,h,b.mp h,E.rank _ (hsub _ aF)]
    · have v : (E.f A).testBit (upSlot i).val=false := Bool.eq_false_iff.mpr (fun p => h (b.mpr p))
      simp [singletonMaskScore,rank,contribution,h,v,E.rank _ (hsub _ aF)]
      omega
  exact cmp ▸ ok

#print axioms eleven_six_large_block_no_four_negative
end UnionClosedBoundary.FiniteMask
