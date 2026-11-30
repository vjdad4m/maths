import CardinalityNineOmissionOrbit

namespace UnionClosedBoundary.NineMask
open Finset

def fixedRelabel (p : MaskRewire) (a : ℕ×Bool) : ℕ×Bool := (rewireMask p a.1,a.2)

def orbitChoiceValid (s : OmissionShape) (S : List (ℕ×Bool))
    (a : ℕ) (q : ℕ × MaskRewire) : Prop :=
  q.1<512 ∧ rewireMask q.2 q.1 = a ∧ shapeOrbitValid s q.2 ∧
  (∀ b∈S, b.1<512) ∧ ((S.map (fixedRelabel q.2)).toFinset = S.toFinset)

instance (s : OmissionShape) (S : List (ℕ×Bool)) (a : ℕ) (q : ℕ × MaskRewire) :
    Decidable (orbitChoiceValid s S a q) := by unfold orbitChoiceValid; infer_instance

/-- Each leaf is a checked integer linear certificate, and each branching
step either fixes one bit or expands a whole checked relabeling orbit. -/
inductive ShapeUnsat (s : OmissionShape) (sMin : ℕ) : List (ℕ×Bool) → Type
  | leaf {S} (L : ShapeLPCombo) (check : lpPass s (shapeHigh s) sMin S L) :
      ShapeUnsat s sMin S
  | split {S} (a : ℕ) (absent : ShapeUnsat s sMin ((a,false)::S))
      (present : ShapeUnsat s sMin ((a,true)::S)) : ShapeUnsat s sMin S
  | orbit {S} (a : ℕ) (P : List (ℕ×MaskRewire))
      (check : ∀ q∈P, orbitChoiceValid s S a q)
      (absent : ShapeUnsat s sMin ((P.map (fun q => (q.1,false))) ++ S))
      (present : ShapeUnsat s sMin ((a,true)::S)) : ShapeUnsat s sMin S

set_option maxHeartbeats 800000 in
theorem shapeUnsat_sound {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (s : OmissionShape) (sMin : ℕ) (S : List (ℕ×Bool))
    (h5 : 1 ≤ (F.filter (fun A => A.card=5)).card)
    (h6 : sMin ≤ (F.filter (fun A => A.card=6)).card)
    (h7 : 2 ≤ (F.filter (fun A => A.card=7)).card)
    (neg : ∀ x : V, score F x < 0)
    (P : ShapeUnsat s sMin S) :
    ∀ E : OmissionShapeEncoding F U, E.shape=s →
      (∀ a b, (a,b)∈S → lpFamilyValue F E.f a = if b then 1 else 0) → False := by
  classical
  induction P with
  | leaf L check =>
    intro E eq fixed
    rw [← eq] at check
    exact shapeLP_check_sound L check
      (model_of_omission_family F U E hsub hu hmin _ E.known sMin h5 h6 h7 neg _ fixed)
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

theorem cardinalityWeighted_shape_proof {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V) (E : OmissionShapeEncoding F U)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (sMin : ℕ) (h5 : 1 ≤ (F.filter (fun A => A.card=5)).card)
    (h6 : sMin ≤ (F.filter (fun A => A.card=6)).card)
    (h7 : 2 ≤ (F.filter (fun A => A.card=7)).card) (P : ShapeUnsat E.shape sMin []) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_contra! n
  have neg (x : V) : score F x < 0 := lt_of_not_ge (fun hx =>
    (not_le_of_gt (n x)) ((score_nonneg_iff F x).mp hx))
  exact shapeUnsat_sound F U hsub hu hmin E.shape sMin [] h5 h6 h7 neg P E rfl (by simp)

#print axioms cardinalityWeighted_shape_proof
end UnionClosedBoundary.NineMask
