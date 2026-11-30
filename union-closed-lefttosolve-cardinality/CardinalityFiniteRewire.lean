import CardinalityFiniteOmissionLPProof
import Mathlib.Logic.Equiv.Fintype

namespace UnionClosedBoundary.FiniteMask
open Finset

variable {n : ℕ}

abbrev MaskRewire (n : ℕ) := List (Fin n)
def rewireFn (p : MaskRewire n) (i : Fin n) : Fin n := p[i.val]?.getD i
def rewireMask (p : MaskRewire n) (x : ℕ) : ℕ :=
  (List.ofFn (fun i : Fin n => i)).foldr
    (fun i a => if x.testBit i.val then 2^(rewireFn p i).val ||| a else a) 0

private theorem rewire_fold (p : MaskRewire n) (x j : ℕ) (xs : List (Fin n)) :
    ((xs.foldr (fun (i : Fin n) a => if x.testBit i.val then 2^(rewireFn p i).val ||| a else a) 0).testBit j = true) ↔
      ∃ i ∈ xs, x.testBit i.val = true ∧ (rewireFn p i).val = j := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldr_cons,List.mem_cons]
    by_cases t : x.testBit i.val = true
    · rw [if_pos t,Nat.testBit_or,Bool.or_eq_true,ih]
      simp only [Nat.testBit_two_pow,decide_eq_true_eq]
      constructor
      · rintro (e|e)
        · exact ⟨i,Or.inl rfl,t,e⟩
        · obtain ⟨k,hk,hk',r⟩ := e
          exact ⟨k,Or.inr hk,hk',r⟩
      · rintro ⟨k,rfl|hk,hk',e⟩
        · exact Or.inl e
        · exact Or.inr ⟨k,hk,hk',e⟩
    · rw [if_neg t,ih]
      exact ⟨fun ⟨k,km,tk,eq⟩ => ⟨k,Or.inr km,tk,eq⟩,
        fun ⟨k,km,tk,eq⟩ => km.elim (fun e => False.elim (t (e ▸ tk))) (fun h => ⟨k,h,tk,eq⟩)⟩

theorem rewireMask_ref (p : MaskRewire n) (x : ℕ) :
    rewireMask p x = code ((decode n x).image (rewireFn p)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [rewireMask,rewire_fold]
  by_cases j9 : j < n
  · let a : Fin n := ⟨j,j9⟩
    have t : ((code ((decode n x).image (rewireFn p))).testBit j = true) ↔
        a ∈ (decode n x).image (rewireFn p) := by
      have h : a ∈ decode n (code ((decode n x).image (rewireFn p))) ↔
          a ∈ (decode n x).image (rewireFn p) := by rw [decode_code]
      refine (show ((code ((decode n x).image (rewireFn p))).testBit j = true) ↔
          a ∈ decode n (code ((decode n x).image (rewireFn p))) from
            ⟨fun q => mem_filter.mpr ⟨mem_univ _,q⟩,fun q => (mem_filter.mp q).2⟩).trans h
    rw [t,mem_image]
    constructor
    · rintro ⟨i,_,hi,eq⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,Fin.ext eq⟩
    · rintro ⟨i,hi,eq⟩
      exact ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,(mem_filter.mp hi).2,congrArg Fin.val eq⟩
  · have b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : n ≤ j)
    rw [Nat.testBit_lt_two_pow ((code_lt _).trans_le b)]
    constructor
    · rintro ⟨i,_,hi,eq⟩
      exact False.elim (j9 (eq ▸ (rewireFn p i).isLt))
    · simp
def rewireValid (p : MaskRewire n) : Prop := (List.ofFn (rewireFn p)).Nodup
instance (p : MaskRewire n) : Decidable (rewireValid p) := inferInstanceAs (Decidable (List.ofFn (rewireFn p)).Nodup)
def rewireFits (H K : List ℕ) (p : MaskRewire n) : Prop :=
  rewireValid p ∧ (H.map (rewireMask p)).toFinset = K.toFinset
instance (H K : List ℕ) (p : MaskRewire n) : Decidable (rewireFits H K p) :=
  inferInstanceAs (Decidable (_ ∧ (_ : Finset ℕ) = _))

theorem rewire_bound (p : MaskRewire n) (a : ℕ) : rewireMask p a < 2^n := by rw [rewireMask_ref]; exact code_lt _
theorem rewire_union (p : MaskRewire n) (a b : ℕ) : rewireMask p (a ||| b) = rewireMask p a ||| rewireMask p b := by
  simp only [rewireMask_ref]
  rw [decode_union,image_union,code_union]
theorem rewire_rank (p : MaskRewire n) (hp : rewireValid p) (a : ℕ) (_ha : a < 2^n) :
    rank n (rewireMask p a) = rank n a := by
  unfold rank
  rw [rewireMask_ref,width_code,card_image_of_injective _ (List.nodup_ofFn.mp hp)]
theorem rewire_inj (p : MaskRewire n) (hp : rewireValid p) {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (e : rewireMask p a = rewireMask p b) : a = b := by
  simp only [rewireMask_ref] at e
  let emb : Fin n ↪ Fin n := ⟨rewireFn p,List.nodup_ofFn.mp hp⟩
  have h : (decode n a).map emb = (decode n b).map emb := by
    simpa [map_eq_image,emb] using code_injective e
  have q := Finset.map_injective emb h
  calc
    a = code (decode n a) := (code_decode n a ha).symm
    _ = code (decode n b) := congrArg code q
    _ = b := code_decode n b hb
theorem rewire_surj (p : MaskRewire n) (hp : rewireValid p) {b : ℕ} (hb : b < 2^n) :
    ∃ a < 2^n, rewireMask p a = b := by
  let e : Fin n ≃ Fin n := Equiv.ofBijective (rewireFn p)
    ⟨List.nodup_ofFn.mp hp,Finite.surjective_of_injective (List.nodup_ofFn.mp hp)⟩
  let S := (decode n b).map e.symm.toEmbedding
  refine ⟨code S,code_lt _,?_⟩
  rw [rewireMask_ref,decode_code]
  have h : S.image (rewireFn p) = decode n b := by
    change S.image e = decode n b
    simp [S,map_eq_image,Finset.image_image]
  rw [h]
  exact code_decode n b hb

/-- A certified slot permutation changes the coordinate convention, without
changing which family members are represented or any verification hypothesis. -/
theorem rewire_encoding_on {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V) (f : Finset V → ℕ) (p : MaskRewire n)
    (H K : List ℕ) (hp : rewireFits H K p)
    (lim : ∀ A, f A < 2^n) (rank : ∀ A ⊆ U, rank n (f A) = A.card)
    (sur : ∀ a < 2^n, ∃ A ⊆ U, f A = a)
    (j : ∀ A B, f (A ∪ B) = f A ||| f B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B)
    (high : ∀ a, a ∈ H ↔ a ∈ F.image f) :
    let g := rewireMask p ∘ f
    (∀ A, g A < 2^n) ∧ (∀ A ⊆ U, FiniteMask.rank n (g A) = A.card) ∧
    (∀ a < 2^n, ∃ A ⊆ U, g A = a) ∧ (∀ A B, g (A ∪ B) = g A ||| g B) ∧
    (∀ A ⊆ U, ∀ B ⊆ U, g A = g B → A = B) ∧
    (∀ a, a ∈ K ↔ a ∈ F.image g) := by
  classical
  dsimp only
  refine ⟨fun A => rewire_bound p _,fun A au => (rewire_rank p hp.1 _ (lim _)).trans (rank _ au),?_,
    fun A B => by dsimp [Function.comp]; rw [j,rewire_union],?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,fa⟩ := rewire_surj p hp.1 hb
    obtain ⟨A,au,ff⟩ := sur a ha
    exact ⟨A,au,by dsimp [Function.comp]; rw [ff,fa]⟩
  · intro A au B bu e
    exact inj _ au _ bu (rewire_inj p hp.1 (lim _) (lim _) e)
  · intro a
    rw [← List.mem_toFinset,← hp.2,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨b,bH,rfl⟩
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ((high b).mp bH)
      exact mem_image_of_mem _ hA
    · intro h
      obtain ⟨A,hA,rfl⟩ := mem_image.mp h
      exact ⟨f A,(high _).mpr (mem_image_of_mem _ hA),rfl⟩

#print axioms rewire_encoding_on
end UnionClosedBoundary.FiniteMask
