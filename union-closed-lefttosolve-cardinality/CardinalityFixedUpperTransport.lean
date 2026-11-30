import CardinalityFiniteOmissionProofTree
import CardinalityFixedWitnessTree
import CardinalityCutLowerWitnessGeneric
import CardinalityFiniteSingleCore

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

/-- Transfer an exact certificate for a fixed upper pattern to
any original family with that pattern after rewire. -/
theorem cardinalityWeighted_eleven_fixed_upper_ordinary
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card)
    (j : Fin 11) (p : MaskRewire 11) (vp : shapeOrbitValid E.shape p)
    (keep : rewireFn p j=j)
    (S : Finset ℕ) (pattern : ((F.image E.f).filter (fun a => a.testBit j.val=true)).image (rewireMask p)=S)
    (fixed : List (ℕ×Bool))
    (values : ∀ q∈fixed, q.1.testBit j.val=true ∧ (q.1∈S ↔ q.2=true))
    (P : ShapeUnsat 11 E.shape fixed) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  let D := orbitEncoding E p vp
  have sd := orbitEncoding_shape E p vp
  by_contra! reject
  have neg (x : V) : score F x<0 :=
    lt_of_not_ge (fun s => (not_le_of_gt (reject x)) ((score_nonneg_iff F x).mp s))
  refine shapeUnsat_sound F U hsub hu hmin E.shape fixed neg P D sd ?_
  intro a b ab
  obtain ⟨a4,m⟩ := values (a,b) ab
  have equiv : a∈F.image D.f ↔ a∈S := by
    rw [←pattern]
    constructor
    · intro one
      obtain ⟨A,aF,e⟩ := mem_image.mp one
      change (orbitEncoding E p vp).f A=a at e
      rw [orbitEncoding_f] at e
      have b4 := rewire_mask_bit p vp.1.1 (E.f A) j
      rw [keep,e] at b4
      exact mem_image.mpr ⟨E.f A,mem_filter.mpr ⟨mem_image_of_mem _ aF,b4.symm.trans a4⟩,e⟩
    · intro one
      obtain ⟨x,xM,e⟩ := mem_image.mp one
      obtain ⟨xI,_⟩ := mem_filter.mp xM
      obtain ⟨A,aF,xa⟩ := mem_image.mp xI
      exact mem_image.mpr ⟨A,aF,(orbitEncoding_f ..).trans ((congrArg (rewireMask p) xa).trans e)⟩
  cases b
  · exact if_neg (fun z => Bool.noConfusion (m.mp (equiv.mp z)))
  · exact if_pos (equiv.mpr (m.mpr rfl))

#print axioms cardinalityWeighted_eleven_fixed_upper_ordinary

/-- The known smaller-ground-set theorem restricts a counterexample to an
upper-score-negative witness. A checked score-bound certificate for
every such witness closes the whole upper pattern. -/
theorem cardinalityWeighted_eleven_fixed_upper_witness
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F,A⊆U)
    (htop : U∈F) (hU : U.card=11)
    (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card)
    (j : Fin 11) (p : MaskRewire 11) (vp : shapeOrbitValid E.shape p)
    (keep : rewireFn p j=j)
    (S : Finset ℕ) (pattern : ((F.image E.f).filter (fun a => a.testBit j.val=true)).image (rewireMask p)=S)
    (fixed : List (ℕ×Bool))
    (values : ∀ q∈fixed, q.1.testBit j.val=true ∧ (q.1∈S ↔ q.2=true))
    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card)
    (cert : ∀ i : Fin 11, (∑ a∈S, singletonMaskScore i a) < 0 →
      Nonempty (ShapeScoreUnsat 11 E.shape i (∑ a∈S, singletonMaskScore i a) fixed)) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  let D := orbitEncoding E p vp
  have sd := orbitEncoding_shape E p vp
  obtain ⟨z,zU,ez⟩ := point_of_slot F U D j
  let G := F.filter (fun A => z∈A)
  have bit (A : Finset V) (aF : A∈F) :
      z∈A ↔ (D.f A).testBit j.val=true :=
    mem_point_iff_bit D z zU j ez A (hsub _ aF)
  have compat (A : Finset V) :
      (D.f A).testBit j.val = (E.f A).testBit j.val := by
    have q := rewire_mask_bit p vp.1.1 (E.f A) j
    rw [keep] at q
    exact q
  have im : G.image D.f = S := by
    rw [←pattern]
    ext a
    constructor
    · intro ma
      obtain ⟨A,aG,e⟩ := mem_image.mp ma
      obtain ⟨aF,za⟩ := mem_filter.mp aG
      have b := (compat A).symm.trans ((bit A aF).mp za)
      exact mem_image.mpr ⟨E.f A,mem_filter.mpr ⟨mem_image_of_mem _ aF,b⟩,
        (orbitEncoding_f E p vp A).symm.trans e⟩
    · intro ma
      obtain ⟨v,vM,e⟩ := mem_image.mp ma
      obtain ⟨vI,v4⟩ := mem_filter.mp vM
      obtain ⟨A,aF,va⟩ := mem_image.mp vI
      have b : z∈A := (bit A aF).mpr ((compat A).trans (va.symm ▸ v4))
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨aF,b⟩,
        (orbitEncoding_f E p vp A).trans ((congrArg (rewireMask p) va).trans e)⟩
  by_contra! reject
  have neg (y : V) : score F y<0 :=
    lt_of_not_ge (fun sy => (not_le_of_gt (reject y)) ((score_nonneg_iff F y).mp sy))
  have smallCut : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤(U.erase z).card →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card := by
    intro J ne cl bound
    exact small J ne cl (by rwa [card_erase_of_mem zU,hU] at bound)
  obtain ⟨y,yErase,below,above⟩ :=
    cardinalityWeighted_locate_lower_witness F U z zU htop hsub hu neg smallCut
  have yU := (mem_erase.mp yErase).2
  obtain ⟨i,yi⟩ := finite_mask_slot_of_point D y yU
  have upper_score : (∑ a∈S, singletonMaskScore i a) = score G y := by
    rw [←im,sum_image (fun _ a _ b eq =>
      D.inj _ (hsub _ (mem_filter.mp a).1) _ (hsub _ (mem_filter.mp b).1) eq)]
    unfold score
    apply sum_congr rfl
    intro A aG
    have aF := (mem_filter.mp aG).1
    have mem := mem_point_iff_bit D y yU i yi A (hsub _ aF)
    by_cases ha : y∈A
    · simp [singletonMaskScore,rank,contribution,ha,mem.mp ha,D.rank _ (hsub _ aF)]
    · have k : (D.f A).testBit i.val=false := Bool.eq_false_iff.mpr (fun v => ha (mem.mpr v))
      simp [singletonMaskScore,rank,contribution,ha,k,D.rank _ (hsub _ aF)]
      omega
  obtain ⟨T⟩ := cert i (upper_score.symm ▸ above)
  have total : (∑ a∈S, singletonMaskScore i a) ≤ score F y := by
    have eq : score (F.filter (fun A => z∉A)) y + score G y = score F y := by
      simpa only [G,score,not_not] using
        (sum_filter_add_sum_filter_not F (fun A => z∉A) (contribution y))
    omega
  refine shapeScoreUnsat_sound F U hsub hu hmin E.shape i _ fixed neg T D sd
    ⟨y,yU,yi,total⟩ ?_
  intro a b ab
  obtain ⟨a4,verdict⟩ := values (a,b) ab
  have member : a∈F.image D.f ↔ a∈S := by
    rw [←im]
    constructor
    · intro yes
      obtain ⟨A,aF,e⟩ := mem_image.mp yes
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨aF,(bit A aF).mpr (e.symm ▸ a4)⟩,e⟩
    · intro yes
      obtain ⟨A,aG,e⟩ := mem_image.mp yes
      exact mem_image.mpr ⟨A,(mem_filter.mp aG).1,e⟩
  cases b
  · exact if_neg (fun ok => Bool.noConfusion (verdict.mp (member.mp ok)))
  · exact if_pos (member.mpr (verdict.mpr rfl))

#print axioms cardinalityWeighted_eleven_fixed_upper_witness
end UnionClosedBoundary.FiniteMask
