import CardinalityElevenLPFast
import CardinalityFiniteOmissionOrbit

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private theorem rank9Quick_at0 : ∀ b : Fin 128,
    rank10Quick (0+b.val)=rank 9 (0+b.val) := by
  decide +kernel

private theorem rank9Quick_at128 : ∀ b : Fin 128,
    rank10Quick (128+b.val)=rank 9 (128+b.val) := by
  decide +kernel

private theorem rank9Quick_at256 : ∀ b : Fin 128,
    rank10Quick (256+b.val)=rank 9 (256+b.val) := by
  decide +kernel

private theorem rank9Quick_at384 : ∀ b : Fin 128,
    rank10Quick (384+b.val)=rank 9 (384+b.val) := by
  decide +kernel

theorem rank9Quick_eq (a : ℕ) (ha : a<512) : rank10Quick a=rank 9 a := by
  by_cases h0 : a<128
  · have v : a-0<128 := by omega
    have e : 0+(a-0)=a := by omega
    simpa only [e] using rank9Quick_at0 ⟨a-0,v⟩
  by_cases h1 : a<256
  · have v : a-128<128 := by omega
    have e : 128+(a-128)=a := by omega
    simpa only [e] using rank9Quick_at128 ⟨a-128,v⟩
  by_cases h2 : a<384
  · have v : a-256<128 := by omega
    have e : 256+(a-256)=a := by omega
    simpa only [e] using rank9Quick_at256 ⟨a-256,v⟩
  have v : a-384<128 := by omega
  have e : 384+(a-384)=a := by omega
  simpa only [e] using rank9Quick_at384 ⟨a-384,v⟩

def binaryNineFastLower (mask : ℕ) (L : ShapeLPCombo 9) : ℤ :=
  let t := LPBin.build 9 (sparseCombo L)
  let T := L.filterMap lpScoreRow
  let all := lpWeightSum T
  ∑ a ∈ range 512, if mask.testBit a then
    let r := rank10Quick a
    min 0 (t.get 9 a + (2*(r:ℤ)+1)*lpMemberWeight T a - ((r:ℤ)+1)*all)
  else 0

theorem binaryNineFastLower_eq (mask : ℕ) (L : ShapeLPCombo 9) :
    binaryNineFastLower mask L=binaryGenericLower 9 mask L := by
  unfold binaryNineFastLower binaryGenericLower
  apply sum_congr rfl
  intro a ha
  rw [rank9Quick_eq a (mem_range.mp ha)]

theorem lpPass_from_nineFast (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo 9) (m : ℕ) (mask : binaryLPSlots 9 s m)
    (legal : L.all (fun p => lpRowLegal H S p.2)=true)
    (gap : lpComboRhs L < binaryNineFastLower m L) :
    lpPass s H S L :=
  lpPass_from_binaryGeneric s H S L m mask legal (binaryNineFastLower_eq m L ▸ gap)

def outerSlots (s : OmissionShape) (k : ℕ) : List ℕ :=
  (List.range 512).filter (fun m => (rank10Quick m==k) && allowsShape 9 s m)

def outerFixed (s : OmissionShape) (d : ℕ) (a : Option ℕ) : List (ℕ×Bool) :=
  (a.toList.map (fun x => (x,true))) ++
    ((outerSlots s 7).map (fun x => (x,decide (x=d))))

structure NineOuterCase (s : OmissionShape) where
  d : ℕ
  a : Option ℕ
  proof : LPProof 9 s (shapeKnown 9 s) (outerFixed s d a)

abbrev NineOuterRoutes := List (ℕ × List (ℕ × (ℕ × MaskRewire 9)))

def outerRouteOf (routes : NineOuterRoutes) (d a : ℕ) : Option (ℕ × MaskRewire 9) :=
  (routes.find? (fun r => r.1==d)).bind fun r =>
    ((r.2.find? (fun q => q.1==a)).orElse fun () =>
      r.2.find? (fun q => q.1==512)).map Prod.snd

def checkOuterRoute (s : OmissionShape) (cs : Array (NineOuterCase s))
    (routes : NineOuterRoutes) (d a : ℕ) : Prop :=
  match outerRouteOf routes d a with
  | none => False
  | some (k,p) =>
    match cs[k]? with
    | none => False
    | some C => shapeOrbitValid s p ∧ rewireMask p d=C.d ∧
        match C.a with
        | none => True
        | some b => rewireMask p a=b

instance (s : OmissionShape) (cs : Array (NineOuterCase s))
    (routes : NineOuterRoutes) (d a : ℕ) : Decidable (checkOuterRoute s cs routes d a) := by
  unfold checkOuterRoute
  split
  · infer_instance
  · split
    · infer_instance
    · rename_i C _
      cases C.a <;> infer_instance

structure NineOuterBoard where
  s : OmissionShape
  cases : Array (NineOuterCase s)
  routes : NineOuterRoutes
  checked : ∀ d∈outerSlots s 7, ∀ a∈outerSlots s 6, a|||d≠d → checkOuterRoute s cases routes d a

theorem nineOuter_mem_slots (s : OmissionShape) (m k : ℕ)
    (ml : m<512) (rk : rank 9 m=k) (allow : allowsShape 9 s m=true) :
    m∈outerSlots s k := by
  unfold outerSlots
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr ml,?_⟩
  simp [rank9Quick_eq _ ml,rk,allow]

private theorem nineOuter_slot_rank {s : OmissionShape} {m k : ℕ} (mem : m∈outerSlots s k) :
    rank 9 m=k := by
  obtain ⟨ml,eq⟩ := List.mem_filter.mp mem
  have l : m<512 := List.mem_range.mp ml
  simpa [rank9Quick_eq _ l] using (Bool.and_eq_true_iff.mp eq).1

/-- Replay a normalized one-septet/outer-sextet certificate on the original family. -/
theorem cardinalityWeighted_nine_outer_board
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U D A : Finset V}
    (E : OmissionShapeEncoding 9 F U) (B : NineOuterBoard) (sh : E.shape=B.s)
    (dF : D∈F) (d7 : D.card=7) (aF : A∈F) (a6 : A.card=6) (out : ¬A⊆D)
    (hsub : ∀ C∈F,C⊆U) (hu : ∀ C∈F, ∀ W∈F,C∪W∈F)
    (hmin : ∀ C∈F,C.Nonempty → 3≤C.card)
    (oneD : ∀ W∈F, W.card=7 → W=D) :
    ∃ i : V, (∑ C∈F.filter (fun C => i∉C), (C.card+1))≤
      ∑ C∈F.filter (fun C => i∈C), C.card := by
  classical
  have dmem : E.f D∈outerSlots B.s 7 :=
    nineOuter_mem_slots _ _ _ (E.bound D) ((E.rank D (hsub D dF)).trans d7)
      (sh ▸ E.allowed D dF)
  have amem : E.f A∈outerSlots B.s 6 :=
    nineOuter_mem_slots _ _ _ (E.bound A) ((E.rank A (hsub A aF)).trans a6)
      (sh ▸ E.allowed A aF)
  have outside : E.f A|||E.f D≠E.f D := by
    intro eq
    apply out
    exact union_eq_right.mp (E.inj _ (union_subset (hsub A aF) (hsub D dF)) _ (hsub D dF)
      ((E.join A D).trans eq))
  have route := B.checked _ dmem _ amem outside
  cases ht : outerRouteOf B.routes (E.f D) (E.f A) with
  | none =>
    exfalso
    simp [checkOuterRoute,ht] at route
  | some v =>
    obtain ⟨k,p⟩ := v
    cases hc : B.cases[k]? with
    | none =>
      exfalso
      simp [checkOuterRoute,ht,hc] at route
    | some C =>
      have legal : shapeOrbitValid B.s p ∧ rewireMask p (E.f D)=C.d ∧
        (match C.a with | none => True | some b => rewireMask p (E.f A)=b) := by
        simp [checkOuterRoute,ht,hc] at route
        exact route
      obtain ⟨pV,eqD,eqA⟩ := legal
      have pv' : shapeOrbitValid E.shape p := sh.symm ▸ pV
      let P := orbitEncoding E p pv'
      have eqShape : P.shape=B.s := (orbitEncoding_shape E p pv').trans sh
      have pd : P.f D=C.d := (orbitEncoding_f E p pv' D).trans eqD
      by_contra! reject
      have neg (x : V) : score F x<0 :=
        lt_of_not_ge (fun h => (not_le_of_gt (reject x)) ((score_nonneg_iff F x).mp h))
      have fixed : ∀ a b, (a,b)∈outerFixed B.s C.d C.a →
          lpFamilyValue F P.f a = if b then 1 else 0 := by
        intro a b hh
        rcases List.mem_append.mp hh with first | last
        · cases aa : C.a with
          | none => simp [aa] at first
          | some t =>
            have pair : (t,true)=(a,b) := by simpa [aa,eq_comm] using first
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
            have pa : P.f A=t := (orbitEncoding_f E p pv' A).trans (by simpa [aa] using eqA)
            have mem : t∈F.image P.f := mem_image.mpr ⟨A,aF,pa⟩
            exact if_pos mem
        obtain ⟨m,mm,em⟩ := List.mem_map.mp last
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj em
        have iffM : m∈F.image P.f ↔ m=C.d := by
          constructor
          · intro hit
            obtain ⟨W,wF,eW⟩ := mem_image.mp hit
            have a7 : W.card=7 := (P.rank W (hsub W wF)).symm.trans
              ((congrArg (rank 9) eW).trans (nineOuter_slot_rank mm))
            exact eW.symm.trans ((congrArg P.f (oneD W wF a7)).trans pd)
          · intro eq
            exact mem_image.mpr ⟨D,dF,pd.trans eq.symm⟩
        by_cases isD : m=C.d
        · have q : lpFamilyValue F P.f m=1 := if_pos (iffM.mpr isD)
          simpa [isD] using q
        · have q : lpFamilyValue F P.f m=0 := if_neg (fun h => isD (iffM.mp h))
          simpa [isD] using q
      have known : (shapeKnown 9 B.s).toFinset ⊆ F.image P.f := eqShape ▸ P.known
      have M := model_of_omission_family F U P hsub hu hmin _ known neg _ fixed
      rw [eqShape] at M
      exact C.proof.sound M

#print axioms cardinalityWeighted_nine_outer_board
end UnionClosedBoundary.FiniteMask
