import CardinalityNinePackedMasks

namespace UnionClosedBoundary.NineMask
open Finset

abbrev MaskRewire := List (Fin 9)
def rewireFn (p : MaskRewire) (i : Fin 9) : Fin 9 := p[i.val]!
def rewireMask (p : MaskRewire) (x : ℕ) : ℕ :=
  (List.ofFn (fun i : Fin 9 => i)).foldr
    (fun i a => if x.testBit i.val then packedSlot (rewireFn p i).val ||| a else a) 0

private theorem rewire_fold (p : MaskRewire) (x j : ℕ) (xs : List (Fin 9)) :
    ((xs.foldr (fun (i : Fin 9) a => if x.testBit i.val then packedSlot (rewireFn p i).val ||| a else a) 0).testBit j = true) ↔
      ∃ i ∈ xs, x.testBit i.val = true ∧ (rewireFn p i).val = j := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldr_cons,List.mem_cons]
    by_cases t : x.testBit i.val = true
    · rw [if_pos t,Nat.testBit_or,Bool.or_eq_true,ih]
      unfold packedSlot
      simp only [testBit_flag,decide_eq_true_eq]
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

theorem rewireMask_ref (p : MaskRewire) (x : ℕ) :
    rewireMask p x = bits ((bitset x).image (rewireFn p)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [rewireMask,rewire_fold]
  by_cases j9 : j < 9
  · let a : Fin 9 := ⟨j,j9⟩
    have t : ((bits ((bitset x).image (rewireFn p))).testBit j = true) ↔
        a ∈ (bitset x).image (rewireFn p) := by
      have h : a ∈ bitset (bits ((bitset x).image (rewireFn p))) ↔
          a ∈ (bitset x).image (rewireFn p) := by rw [bitset_bits]
      refine (show ((bits ((bitset x).image (rewireFn p))).testBit j = true) ↔
          a ∈ bitset (bits ((bitset x).image (rewireFn p))) from
            ⟨fun q => mem_filter.mpr ⟨mem_univ _,q⟩,fun q => (mem_filter.mp q).2⟩).trans h
    rw [t,mem_image]
    constructor
    · rintro ⟨i,_,hi,eq⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,Fin.ext eq⟩
    · rintro ⟨i,hi,eq⟩
      exact ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,(mem_filter.mp hi).2,congrArg Fin.val eq⟩
  · have b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 9 ≤ j)
    rw [Nat.testBit_lt_two_pow ((bits_lt _).trans_le b)]
    constructor
    · rintro ⟨i,_,hi,eq⟩
      exact False.elim (j9 (eq ▸ (rewireFn p i).isLt))
    · simp
def rewireValid (p : MaskRewire) : Prop := (List.ofFn (rewireFn p)).Nodup
instance (p : MaskRewire) : Decidable (rewireValid p) := inferInstanceAs (Decidable (List.ofFn (rewireFn p)).Nodup)
def rewireFits (H K : List ℕ) (p : MaskRewire) : Prop :=
  rewireValid p ∧ (H.map (rewireMask p)).toFinset = K.toFinset
instance (H K : List ℕ) (p : MaskRewire) : Decidable (rewireFits H K p) :=
  inferInstanceAs (Decidable (_ ∧ (_ : Finset ℕ) = _))

theorem rewire_bound (p : MaskRewire) (a : ℕ) : rewireMask p a < 512 := by rw [rewireMask_ref]; exact bits_lt _
theorem rewire_union (p : MaskRewire) (a b : ℕ) : rewireMask p (a ||| b) = rewireMask p a ||| rewireMask p b := by
  simp only [rewireMask_ref]
  rw [bitset_union,image_union,bits_union]
theorem rewire_rank (p : MaskRewire) (hp : rewireValid p) (a : ℕ) (ha : a < 512) :
    width (rewireMask p a) = width a := by
  rw [rewireMask_ref,rank_bits,card_image_of_injective _ (List.nodup_ofFn.mp hp)]
  exact (width_agrees ⟨a,ha⟩).symm
theorem rewire_inj (p : MaskRewire) (hp : rewireValid p) {a b : ℕ} (ha : a < 512) (hb : b < 512)
    (e : rewireMask p a = rewireMask p b) : a = b := by
  simp only [rewireMask_ref] at e
  let emb : Fin 9 ↪ Fin 9 := ⟨rewireFn p,List.nodup_ofFn.mp hp⟩
  have h : (bitset a).map emb = (bitset b).map emb := by
    simpa [map_eq_image,emb] using bits_injective e
  have q := Finset.map_injective emb h
  calc
    a = bits (bitset a) := (invBits ⟨a,ha⟩).symm
    _ = bits (bitset b) := congrArg bits q
    _ = b := invBits ⟨b,hb⟩
theorem rewire_surj (p : MaskRewire) (hp : rewireValid p) {b : ℕ} (hb : b < 512) :
    ∃ a < 512, rewireMask p a = b := by
  let e : Fin 9 ≃ Fin 9 := Equiv.ofBijective (rewireFn p)
    ⟨List.nodup_ofFn.mp hp,Finite.surjective_of_injective (List.nodup_ofFn.mp hp)⟩
  let S := (bitset b).map e.symm.toEmbedding
  refine ⟨bits S,bits_lt _,?_⟩
  rw [rewireMask_ref,bitset_bits]
  have h : S.image (rewireFn p) = bitset b := by
    change S.image e = bitset b
    simp [S,map_eq_image,Finset.image_image]
  rw [h]
  exact invBits ⟨b,hb⟩

/-- A certified slot permutation changes the coordinate convention, without
changing which family members are represented or any verification hypothesis. -/
theorem rewire_encoding {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V) (f : Finset V → ℕ) (p : MaskRewire)
    (H K : List ℕ) (hp : rewireFits H K p)
    (lim : ∀ A, f A < 512) (rank : ∀ A ⊆ U, width (f A) = A.card)
    (sur : ∀ a < 512, ∃ A ⊆ U, f A = a)
    (j : ∀ A B, f (A ∪ B) = f A ||| f B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B)
    (high : ∀ a, a ∈ H ↔ a ∈ (F.filter (fun A => 7 ≤ A.card)).image f) :
    let g := rewireMask p ∘ f
    (∀ A, g A < 512) ∧ (∀ A ⊆ U, width (g A) = A.card) ∧
    (∀ a < 512, ∃ A ⊆ U, g A = a) ∧ (∀ A B, g (A ∪ B) = g A ||| g B) ∧
    (∀ A ⊆ U, ∀ B ⊆ U, g A = g B → A = B) ∧
    (∀ a, a ∈ K ↔ a ∈ (F.filter (fun A => 7 ≤ A.card)).image g) := by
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

#print axioms rewire_encoding
end UnionClosedBoundary.NineMask
