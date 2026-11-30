import CardinalityElevenLPWithLower

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

/-- The singleton score row is exactly the original family's point score,
without making the negative-score assumption. -/
theorem lpFamily_score_exact {V : Type*} [DecidableEq V] {n : ℕ}
    (F : Finset (Finset V)) (U : Finset V) (E : OmissionShapeEncoding n F U)
    (hsub : ∀ A ∈ F, A ⊆ U) (x : V) (xu : x∈U)
    (i : Fin n) (xi : E.f {x}=2^i.val) :
    lpEval n (lpFamilyValue F E.f) (singletonMaskScore i) = score F x := by
  classical
  let K := F.image E.f
  have hK : K ⊆ range (2^n) := by
    intro a aK
    obtain ⟨A,_,rfl⟩ := mem_image.mp aK
    exact mem_range.mpr (E.bound A)
  have eq : lpEval n (lpFamilyValue F E.f) (singletonMaskScore i) =
      ∑ a ∈ K, singletonMaskScore i a := by
    unfold lpEval
    rw [← sum_subset hK (fun u _ no => by
      have z : lpFamilyValue F E.f u=0 := if_neg no
      rw [z,mul_zero])]
    exact sum_congr rfl (fun a yes => by
      have o : lpFamilyValue F E.f a=1 := if_pos yes
      rw [o,mul_one])
  rw [eq, show K=F.image E.f by rfl,
    sum_image (fun _ a _ b e => E.inj _ (hsub _ a) _ (hsub _ b) e)]
  unfold score
  apply sum_congr rfl
  intro A aF
  have bit := mem_point_iff_bit E x xu i xi A (hsub _ aF)
  by_cases e : x∈A
  · simp [singletonMaskScore,rank,contribution,e,bit.mp e,E.rank _ (hsub _ aF)]
  · have k : (E.f A).testBit i.val = false :=
      Bool.eq_false_iff.mpr (fun v => e (bit.mpr v))
    simp [singletonMaskScore,rank,contribution,e,k,E.rank _ (hsub _ aF)]
    omega

/-- Exact finite branching with one distinguished witness coordinate.
Only rewires that fix that coordinate may be used in an orbit branch. -/
inductive ShapeScoreUnsat (n : ℕ) (s : OmissionShape) (i : Fin n) (b : ℤ) :
    List (ℕ×Bool) → Type
  | leaf {S} (L : ShapeLPCombo n) (w : ℕ) (check : lowerScorePass s (shapeKnown n s) S i b L w) :
      ShapeScoreUnsat n s i b S
  | split {S} (a : ℕ) (absent : ShapeScoreUnsat n s i b ((a,false)::S))
      (present : ShapeScoreUnsat n s i b ((a,true)::S)) :
      ShapeScoreUnsat n s i b S
  | orbit {S} (a : ℕ) (P : List (ℕ×MaskRewire n))
      (check : ∀ q∈P, orbitChoiceValid s S a q ∧ rewireFn q.2 i = i)
      (absent : ShapeScoreUnsat n s i b ((P.map (fun q => (q.1,false))) ++ S))
      (present : ShapeScoreUnsat n s i b ((a,true)::S)) :
      ShapeScoreUnsat n s i b S

set_option maxHeartbeats 850000 in
theorem shapeScoreUnsat_sound {V : Type*} [DecidableEq V] {n : ℕ}
    (F : Finset (Finset V)) (U : Finset V)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (s : OmissionShape) (i : Fin n) (bound : ℤ) (S : List (ℕ×Bool))
    (neg : ∀ x : V, score F x < 0)
    (P : ShapeScoreUnsat n s i bound S) :
    ∀ E : OmissionShapeEncoding n F U, E.shape=s →
      (∃ x ∈ U, E.f {x}=2^i.val ∧ bound≤score F x) →
      (∀ a b, (a,b)∈S → lpFamilyValue F E.f a = if b then 1 else 0) → False := by
  classical
  induction P with
  | leaf L weight check =>
    intro E eq witness fixed
    obtain ⟨x,xU,xi,sx⟩ := witness
    rw [← eq] at check
    let M := model_of_omission_family F U E hsub hu hmin _ E.known neg _ fixed
    apply lowerScorePass_sound M check
    change bound ≤ lpEval n (lpFamilyValue F E.f) (singletonMaskScore i)
    rwa [lpFamily_score_exact F U E hsub x xU i xi]
  | @split S a _ _ zero one =>
    intro E eq witness fixed
    by_cases h : a ∈ F.image E.f
    · exact one E eq witness (fun b e eqb => by
        rcases List.mem_cons.mp eqb with r|r
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
          exact if_pos h
        · exact fixed _ _ r)
    · exact zero E eq witness (fun b e eqb => by
        rcases List.mem_cons.mp eqb with r|r
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
          exact if_neg h
        · exact fixed _ _ r)
  | @orbit S a P valid _ _ zero one =>
    intro E eq witness fixed
    by_cases e : ∃ z∈P, z.1∈F.image E.f
    · obtain ⟨⟨b,p⟩,bp,bf⟩ := e
      obtain ⟨⟨bl,pb,hp,sb,es⟩,keep⟩ := valid _ bp
      have hp' : shapeOrbitValid E.shape p := eq.symm ▸ hp
      let D := orbitEncoding E p hp'
      have wD : ∃ x∈U, D.f {x}=2^i.val ∧ bound≤score F x := by
        obtain ⟨x,xU,xi,lo⟩ := witness
        refine ⟨x,xU,?_,lo⟩
        rw [orbitEncoding_f,xi,rewireMask_ref,←code_singleton i,decode_code,image_singleton,keep]
      apply one D ((orbitEncoding_shape E p hp').trans eq) wD
      intro q v qmem
      rcases List.mem_cons.mp qmem with yes|old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj yes
        change lpFamilyValue F D.f q = 1
        rw [← pb,orbitEncoding_value E p hp' b bl]
        exact if_pos bf
      · have g : (q,v)∈(S.map (fixedRelabel p)).toFinset := es.symm ▸ List.mem_toFinset.mpr old
        obtain ⟨⟨k,l⟩,h,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp g)
        have fq : rewireMask p k=q := congrArg Prod.fst eq
        have lv : l=v := congrArg Prod.snd eq
        rw [← fq,orbitEncoding_value E p hp' k (sb _ h),fixed k l h,lv]
    · apply zero E eq witness
      intro b v h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
        have z : w.1=b := congrArg Prod.fst eq
        have q : false=v := congrArg Prod.snd eq
        rw [← z,← q]
        exact if_neg (fun f => e ⟨w,hw,f⟩)
      · exact fixed _ _ h

#print axioms lpFamily_score_exact
#print axioms shapeScoreUnsat_sound
end UnionClosedBoundary.FiniteMask
