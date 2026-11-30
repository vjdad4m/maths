import CardinalitySixUpperTotal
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

def sixLargeSlot (i : Fin 5) : Fin 11 := ⟨i.val,i.isLt.trans (by decide)⟩

private theorem sixLargeScore : ∀ i : Fin 5, ∀ a : Fin 32,
    sixUpperScore i.val a.val=singletonMaskScore (sixLargeSlot i) (2016+a.val) := by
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
  obtain ⟨y,yU,ey⟩ := point_of_slot F U E (sixLargeSlot i)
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
    have b := mem_point_iff_bit E y yU (sixLargeSlot i) ey A (hsub _ aF)
    have c := sixLargeScore i ⟨codeOpt A,rangeA A⟩
    change sixUpperScore i.val (codeOpt A) = singletonMaskScore (sixLargeSlot i) (2016+codeOpt A) at c
    rw [c,←lift A gA]
    by_cases h : y∈A
    · simp [singletonMaskScore,rank,contribution,h,b.mp h,E.rank _ (hsub _ aF)]
    · have v : (E.f A).testBit (sixLargeSlot i).val=false := Bool.eq_false_iff.mpr (fun p => h (b.mpr p))
      simp [singletonMaskScore,rank,contribution,h,v,E.rank _ (hsub _ aF)]
      omega
  exact cmp ▸ ok

#print axioms eleven_six_large_block_no_four_negative

private theorem sixLarge_all_mandatory : ∀ a : Fin 32, ∀ i : Fin 11, 5≤i.val →
    (2016+a.val).testBit i.val=true := by decide +kernel

/-- A large six-coatom block closes by deletion if all five optional
points have nonnegative upper scores. The other six never contribute
negatively in the upper slice. -/
theorem cardinalityWeighted_eleven_six_large_safe_given_ten
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (sh : E.shape=sixLargeShape)
    (safe : ∀ i : Fin 5, 0≤∑ a∈(F.image E.f).filter (fun a => a.testBit 5=true),
      singletonMaskScore (sixLargeSlot i) a)
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  obtain ⟨z,zU,eqz⟩ := point_of_slot F U E 5
  let G := F.filter (fun A => ¬Disjoint ({z} : Finset V) A)
  have bit (A : Finset V) (aF : A∈F) :
      (¬Disjoint ({z} : Finset V) A) ↔ (E.f A).testBit 5=true := by
    have h := mem_point_iff_bit E z zU 5 eqz A (hsub _ aF)
    change (z∈A ↔ (E.f A).testBit 5=true) at h
    simpa only [disjoint_singleton_left,not_not] using h
  have im : G.image E.f = (F.image E.f).filter (fun a => a.testBit 5=true) := by
    ext q
    constructor
    · intro qg
      obtain ⟨A,aG,rfl⟩ := mem_image.mp qg
      obtain ⟨aF,aZ⟩ := mem_filter.mp aG
      exact mem_filter.mpr ⟨mem_image_of_mem _ aF,(bit A aF).mp aZ⟩
    · intro qF
      obtain ⟨img,z⟩ := mem_filter.mp qF
      obtain ⟨A,aF,rfl⟩ := mem_image.mp img
      exact mem_image_of_mem _ (mem_filter.mpr ⟨aF,(bit A aF).mpr z⟩)
  refine cardinalityWeighted_cut_lift F U {z} htop hsub hu
    (singleton_subset_iff.mpr zU) (singleton_nonempty z) ?_ ?_ ?_
  · intro J n cl sz
    exact small J n cl (by rwa [card_sdiff_of_subset (singleton_subset_iff.mpr zU),hU,card_singleton] at sz)
  · intro A _ za
    exact singleton_subset_iff.mpr (by simpa only [disjoint_singleton_left,not_not] using za)
  · intro y yCut
    have yU := (mem_sdiff.mp yCut).1
    refine ⟨y,yU,fun _ _ t => t,?_⟩
    change 0≤score G y
    obtain ⟨i,iy⟩ := finite_mask_slot_of_point E y yU
    by_cases il : i.val<5
    · let j : Fin 5 := ⟨i.val,il⟩
      have ij : sixLargeSlot j=i := Fin.ext rfl
      have bound := safe j
      rw [ij,←im,sum_image (fun A aG B bG eq =>
        E.inj _ (hsub _ (mem_filter.mp aG).1) _ (hsub _ (mem_filter.mp bG).1) eq)] at bound
      have cmp : (∑ A∈G, singletonMaskScore i (E.f A))=score G y := by
        unfold score
        apply sum_congr rfl
        intro A aG
        have aF := (mem_filter.mp aG).1
        have e := mem_point_iff_bit E y yU i iy A (hsub _ aF)
        by_cases ya : y∈A
        · simp [singletonMaskScore,rank,contribution,ya,e.mp ya,E.rank _ (hsub _ aF)]
        · have zb : (E.f A).testBit i.val=false :=
            Bool.eq_false_iff.mpr (fun hit => ya (e.mpr hit))
          simp [singletonMaskScore,rank,contribution,ya,zb,E.rank _ (hsub _ aF)]
          omega
      exact cmp ▸ bound
    · unfold score
      apply sum_nonneg
      intro A aG
      obtain ⟨aF,aZ⟩ := mem_filter.mp aG
      have hx := (bit A aF).mp aZ
      have aa : allowsShape 11 sixLargeShape (E.f A)=true := sh ▸ E.allowed A aF
      have calcMask := sixLargeMask_check ⟨E.f A,E.bound A⟩ aa hx
      change E.f A=2016+E.f A%32 at calcMask
      have zb : (E.f A).testBit i.val=true := by
        have t := sixLarge_all_mandatory ⟨E.f A%32,Nat.mod_lt _ (by decide)⟩ i (by omega)
        rw [calcMask]
        exact t
      have ya := (mem_point_iff_bit E y yU i iy A (hsub _ aF)).mpr zb
      simp [contribution,ya]

#print axioms cardinalityWeighted_eleven_six_large_safe_given_ten

/-- The total optional upper score is nonnegative in the original
eleven-point omission encoding, not just in the quotient cube. -/
theorem eleven_six_large_total_nonnegative
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (sh : E.shape=sixLargeShape) :
    0≤∑ i∈range 5, ∑ a∈(F.image E.f).filter (fun m => m.testBit 5=true),
      singletonMaskScore (sixLargeSlot ⟨i%5,Nat.mod_lt _ (by decide)⟩) a := by
  classical
  let M := (F.image E.f).filter (fun m => m.testBit 5=true)
  let q (a : ℕ) := a%32
  let S := M.image q
  have lift (a : ℕ) (am : a∈M) : a=2016+q a := by
    obtain ⟨ai,m5⟩ := mem_filter.mp am
    obtain ⟨A,aF,rfl⟩ := mem_image.mp ai
    have h : allowsShape 11 sixLargeShape (E.f A)=true := sh ▸ E.allowed A aF
    exact sixLargeMask_check ⟨E.f A,E.bound A⟩ h m5
  have merged (a : ℕ) (am : a∈M) (b : ℕ) (bm : b∈M) : a|||b∈M := by
    obtain ⟨aI,a5⟩ := mem_filter.mp am
    obtain ⟨bI,_⟩ := mem_filter.mp bm
    obtain ⟨A,aF,rfl⟩ := mem_image.mp aI
    obtain ⟨B,bF,rfl⟩ := mem_image.mp bI
    refine mem_filter.mpr ⟨E.join A B ▸ mem_image_of_mem _ (hu _ aF _ bF),?_⟩
    simp [Nat.testBit_or,a5]
  have small (a : ℕ) : q a<32 := Nat.mod_lt _ (by decide)
  have closure (a : ℕ) (aS : a∈S) (b : ℕ) (bS : b∈S) : a|||b∈S := by
    obtain ⟨u,um,rfl⟩ := mem_image.mp aS
    obtain ⟨v,vm,rfl⟩ := mem_image.mp bS
    refine mem_image.mpr ⟨u|||v,merged u um v vm,?_⟩
    change (u|||v)%32=q u|||q v
    calc
      _ = ((2016+q u)|||(2016+q v))%32 :=
        congrArg₂ (fun a b : ℕ => (a|||b)%32) (lift u um) (lift v vm)
      _ = _ := sixLargeJoin ⟨q u,small u⟩ ⟨q v,small v⟩
  have known (a : ℕ) (h : a∈sixUpperKnown) : a∈S := by
    obtain ⟨m,b,c⟩ := sixLargeKnown a h
    refine mem_image.mpr ⟨2016+a,mem_filter.mpr ⟨?_,b⟩,c⟩
    exact E.known (List.mem_toFinset.mpr (sh.symm ▸ m))
  have bound := sixUpper_total_nonnegative S (fun _ aS => by
    obtain ⟨a,_,rfl⟩ := mem_image.mp aS
    exact small a) closure known
  have inj : Set.InjOn q M := by
    intro a am b bm h
    exact (lift a am).trans ((congrArg (fun x => 2016+x) h).trans (lift b bm).symm)
  have e : (∑ i∈range 5, ∑ a∈S, sixUpperScore i a) =
      ∑ i∈range 5, ∑ a∈M, singletonMaskScore (sixLargeSlot ⟨i%5,Nat.mod_lt _ (by decide)⟩) a := by
    apply sum_congr rfl
    intro i ix
    have hi := mem_range.mp ix
    rw [show S=M.image q by rfl,sum_image inj]
    apply sum_congr rfl
    intro a am
    let j : Fin 5 := ⟨i,hi⟩
    have qv := sixLargeScore j ⟨q a,small a⟩
    change sixUpperScore i (q a)=singletonMaskScore (sixLargeSlot j) (2016+q a) at qv
    have jj : (⟨i%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=j := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [jj]
    exact qv.trans (congrArg (singletonMaskScore (sixLargeSlot j)) (lift a am).symm)
  exact e ▸ bound

#print axioms eleven_six_large_total_nonnegative
end UnionClosedBoundary.FiniteMask
