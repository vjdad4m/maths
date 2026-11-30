import CardinalityFiniteLPStrong
import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

/-- Each leaf is a checked integer linear certificate, and each branching
step either fixes one bit or expands a whole checked relabeling orbit. -/
inductive StrongShapeUnsat (n : ℕ) (s : OmissionShape) : List (ℕ×Bool) → Type
  | leaf {S} (L : StrongLPCombo n) (check : strongPass s (shapeKnown n s) S L) :
      StrongShapeUnsat n s S
  | split {S} (a : ℕ) (absent : StrongShapeUnsat n s ((a,false)::S))
      (present : StrongShapeUnsat n s ((a,true)::S)) : StrongShapeUnsat n s S
  | orbit {S} (a : ℕ) (P : List (ℕ×MaskRewire n))
      (check : ∀ q∈P, orbitChoiceValid s S a q)
      (absent : StrongShapeUnsat n s ((P.map (fun q => (q.1,false))) ++ S))
      (present : StrongShapeUnsat n s ((a,true)::S)) : StrongShapeUnsat n s S

set_option maxHeartbeats 800000 in
theorem strongShapeUnsat_sound {V : Type*} [DecidableEq V] {n : ℕ}
    (F : Finset (Finset V)) (U : Finset V)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (s : OmissionShape) (S : List (ℕ×Bool))
    (neg : ∀ x : V, score F x < 0)
    (P : StrongShapeUnsat n s S) :
    ∀ E : OmissionShapeEncoding n F U, E.shape=s →
      (∀ a b, (a,b)∈S → lpFamilyValue F E.f a = if b then 1 else 0) → False := by
  classical
  induction P with
  | leaf L check =>
    intro E eq fixed
    rw [← eq] at check
    exact strongLP_check_sound L check
      (model_of_omission_family F U E hsub hu hmin _ E.known neg _ fixed)
  | @split S a _ _ zero one =>
    intro E eq fixed
    by_cases h : a ∈ F.image E.f
    · exact one E eq (fun b e eqb => by
        rcases List.mem_cons.mp eqb with r|r
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
          exact if_pos h
        · exact fixed _ _ r)
    · exact zero E eq (fun b e eqb => by
        rcases List.mem_cons.mp eqb with r|r
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
          exact if_neg h
        · exact fixed _ _ r)
  | @orbit S a P valid _ _ zero one =>
    intro E eq fixed
    by_cases e : ∃ z∈P, z.1∈F.image E.f
    · obtain ⟨⟨b,p⟩,bp,bf⟩ := e
      obtain ⟨bl,pb,hp,sb,es⟩ := valid _ bp
      have hp' : shapeOrbitValid E.shape p := eq.symm ▸ hp
      let D := orbitEncoding E p hp'
      apply one D ((orbitEncoding_shape E p hp').trans eq)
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
    · apply zero E eq
      intro b v h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
        have z := congrArg Prod.fst eq
        have q := congrArg Prod.snd eq
        change w.1=b at z
        change false=v at q
        rw [← z,← q]
        exact if_neg (fun f => e ⟨w,hw,f⟩)
      · exact fixed _ _ h

theorem cardinalityWeighted_strong_shape_proof {V : Type*} [DecidableEq V] {n : ℕ}
    (F : Finset (Finset V)) (U : Finset V) (E : OmissionShapeEncoding n F U)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (P : StrongShapeUnsat n E.shape []) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_contra! rejected
  have neg (x : V) : score F x < 0 := lt_of_not_ge (fun hx =>
    (not_le_of_gt (rejected x)) ((score_nonneg_iff F x).mp hx))
  exact strongShapeUnsat_sound F U hsub hu hmin E.shape [] neg P E rfl (by simp)

#print axioms cardinalityWeighted_strong_shape_proof
end UnionClosedBoundary.FiniteMask
