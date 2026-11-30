import CardinalityNineMask
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Prod

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- Without eight-sets, distinct seven-sets on nine points join to the top. -/
theorem nine_distinct_seven_union
    (F : Finset (Finset V)) (U A B : Finset V)
    (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hn8 : ∀ A ∈ F, A.card ≠ 8)
    (hA : A ∈ F) (hB : B ∈ F) (hA7 : A.card = 7) (hB7 : B.card = 7)
    (hne : A ≠ B) : A ∪ B = U := by
  have lo : 7 < (A ∪ B).card := by
    by_contra! h
    have e1 : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
    have e2 : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (e1.trans e2.symm)
  exact eq_of_subset_of_card_le (union_subset (hsub _ hA) (hsub _ hB)) (by
    have h := hn8 _ (hu _ hA _ hB)
    omega)

private def slotValue {k : ℕ} (hk : k ≤ 4) (i : Fin k) (j : Fin 2) : Fin 9 :=
  ⟨2*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

private theorem slotInj {k : ℕ} (hk : k ≤ 4) (i : Fin k) :
    Function.Injective (slotValue hk i) := by
  intro a b h
  apply Fin.ext
  have eq := congrArg Fin.val h
  dsimp only [slotValue] at eq
  omega

private def slot {k : ℕ} (hk : k ≤ 4) (i : Fin k) : Finset (Fin 9) :=
  univ.map ⟨slotValue hk i,slotInj hk i⟩

/-- Label disjoint two-point blocks with the adjacent pairs of coordinates. -/
private theorem normalize_pairs {k : ℕ} (hk : k ≤ 4)
    (B : Fin k → Finset (Fin 9)) (hB : ∀ i, (B i).card = 2)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∃ σ : Equiv.Perm (Fin 9), ∀ i, (B i).map σ.toEmbedding = slot hk i := by
  let e (i : Fin k) : B i ≃ Fin 2 := (B i).equivFinOfCardEq (hB i)
  let f (x : Fin k × Fin 2) : Fin 9 := ((e x.1).symm x.2).val
  let g (x : Fin k × Fin 2) : Fin 9 := slotValue hk x.1 x.2
  have hf : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hh
    have ei : i = j := by
      by_contra h
      have a1 := ((e i).symm a).property
      have b1 := ((e j).symm b).property
      change ((e i).symm a).val = ((e j).symm b).val at hh
      exact Finset.disjoint_left.mp (hdis i j h) a1 (hh.symm ▸ b1)
    subst j
    have eb : a = b := (e i).symm.injective (Subtype.ext hh)
    exact Prod.ext rfl eb
  have hg : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hh
    have h := congrArg Fin.val hh
    change 2*i.val+a.val = 2*j.val+b.val at h
    have ha := a.isLt
    have hb := b.isLt
    have e₁ : i = j := Fin.ext (by omega)
    have e₂ : a = b := Fin.ext (by omega)
    exact Prod.ext e₁ e₂
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ,?_⟩
  intro i
  ext a
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    let j : Fin 2 := e i ⟨x,hx⟩
    have hc : f (i,j) = x := by simp [f,j]
    have hb := hσ (i,j)
    change σ (f (i,j)) = slotValue hk i j at hb
    rw [hc] at hb
    exact mem_map.mpr ⟨j,mem_univ _,hb.symm⟩
  · intro ha
    obtain ⟨j,_,hj⟩ := mem_map.mp ha
    have hb := hσ (i,j)
    change σ (f (i,j)) = slotValue hk i j at hb
    exact mem_map.mpr ⟨f (i,j),((e i).symm j).property,hb.trans hj⟩

def nineSeven (i : ℕ) : ℕ := 511 ^^^ (3 <<< (2*i))

private theorem slot_omits {k : ℕ} (hk : k ≤ 4) (i : Fin k) :
    bits ((univ : Finset (Fin 9)) \ slot hk i) = nineSeven i.val := by
  let j : Fin 4 := ⟨i.val,by have := i.isLt; omega⟩
  have hh : ∀ j : Fin 4, bits ((univ : Finset (Fin 9)) \ slot (by decide : 4 ≤ 4) j) =
      nineSeven j.val := by decide +kernel
  exact hh j

/-- Encode a nine-point family with chosen seven-sets, labeling their
disjoint complementary pairs canonically. -/
theorem encode_nine_choose_sevens_full
    (F : Finset (Finset V)) (U : Finset V) (K : Finset (Finset V)) (k : ℕ)
    (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hn8 : ∀ A ∈ F, A.card ≠ 8) (hK : K.card = k) (hk : k ≤ 4)
    (hKF : ∀ A ∈ K, A ∈ F ∧ A.card = 7) :
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ x < 512, ∃ A ⊆ U, enc A = x) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      K.image enc = (range k).image nineSeven := by
  classical
  let p : U ≃ Fin 9 := U.equivFinOfCardEq hU
  let e : K ≃ Fin k := K.equivFinOfCardEq hK
  let A (i : Fin k) : K := e.symm i
  let f₀ (A : Finset V) : Finset (Fin 9) := (A.subtype (fun a => a ∈ U)).map p.toEmbedding
  have mem0 (x : U) (S : Finset V) : p x ∈ f₀ S ↔ x.val ∈ S := by simp [f₀]
  have card0 (S : Finset V) (hS : S ⊆ U) : (f₀ S).card = S.card := by
    rw [card_map,card_subtype,filter_eq_self.mpr hS]
  let B (i : Fin k) := f₀ (U \ (A i).val)
  have hB (i : Fin k) : (B i).card = 2 := by
    rw [card0 _ sdiff_subset,card_sdiff_of_subset (hsub _ (hKF _ (A i).property).1),hU,
      (hKF _ (A i).property).2]
  have bDis (i j : Fin k) (hne : i ≠ j) : Disjoint (B i) (B j) := by
    have hne' : (A i).val ≠ (A j).val := fun h => hne (e.symm.injective (Subtype.ext h))
    have h := nine_distinct_seven_union F U (A i).val (A j).val hU hsub hu hn8
      (hKF _ (A i).property).1 (hKF _ (A j).property).1
      (hKF _ (A i).property).2 (hKF _ (A j).property).2 hne'
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨z,rfl⟩ := p.surjective x
    obtain ⟨_,zi⟩ := mem_sdiff.mp ((mem0 _ _).mp hxi)
    obtain ⟨_,zj⟩ := mem_sdiff.mp ((mem0 _ _).mp hxj)
    have hz : z.val ∈ (A i).val ∪ (A j).val := h.symm ▸ z.property
    exact (mem_union.mp hz).elim zi zj
  obtain ⟨σ,hσ⟩ := normalize_pairs hk B hB bDis
  let f (S : Finset V) := (f₀ S).map σ.toEmbedding
  let enc (S : Finset V) := bits (f S)
  have memf (x : U) (S : Finset V) : σ (p x) ∈ f S ↔ x.val ∈ S := by simp [f,mem0]
  have rank (S : Finset V) (hS : S ⊆ U) :
      width (enc S) = S.card := by rw [rank_bits,card_map,card0 _ hS]
  have join (P Q : Finset V) : enc (P ∪ Q) = enc P ||| enc Q := by
    have eq : f (P ∪ Q) = f P ∪ f Q := by
      ext t
      obtain ⟨y,rfl⟩ := σ.surjective t
      obtain ⟨x,rfl⟩ := p.surjective y
      simp only [memf,mem_union]
    change bits (f (P ∪ Q)) = bits (f P) ||| bits (f Q)
    rw [eq,bits_union]
  have inj (P : Finset V) (hP : P ⊆ U) (Q : Finset V) (hQ : Q ⊆ U)
      (h : enc P = enc Q) : P = Q := by
    have hh := bits_injective h
    ext z
    constructor
    · intro hz
      exact (memf ⟨z,hP hz⟩ Q).mp (hh ▸ (memf ⟨z,hP hz⟩ P).mpr hz)
    · intro hz
      exact (memf ⟨z,hQ hz⟩ P).mp (hh.symm ▸ (memf ⟨z,hQ hz⟩ Q).mpr hz)
  have mark (i : Fin k) : enc (A i).val = nineSeven i.val := by
    have eq : f (A i).val = univ \ slot hk i := by
      rw [← hσ i]
      ext t
      obtain ⟨y,rfl⟩ := σ.surjective t
      obtain ⟨x,rfl⟩ := p.surjective y
      change σ (p x) ∈ f (A i).val ↔ σ (p x) ∈ univ \ f (U \ (A i).val)
      simp [memf,x.property]
    change bits (f (A i).val) = _
    rw [eq,slot_omits]
  have surj (x : ℕ) (hx : x < 512) : ∃ S ⊆ U, enc S = x := by
    let S := U.filter (fun a => ∀ (ha : a ∈ U), σ (p ⟨a,ha⟩) ∈ bitset x)
    have es : f S = bitset x := by
      ext t
      obtain ⟨y,rfl⟩ := σ.surjective t
      obtain ⟨a,rfl⟩ := p.surjective y
      rw [memf,mem_filter]
      exact ⟨fun h => h.2 a.property,fun h => ⟨a.property,fun _ => h⟩⟩
    refine ⟨S,filter_subset _ _,?_⟩
    change bits (f S) = x
    rw [es]
    exact invBits ⟨x,hx⟩
  refine ⟨enc,fun _ => bits_lt _,rank,surj,join,inj,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hy
    let i := e ⟨S,hS⟩
    have h : (A i).val = S := by simp [A,i]
    rw [← h,mark]
    exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,rfl⟩
  · intro hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    let i : Fin k := ⟨a,mem_range.mp ha⟩
    exact mem_image.mpr ⟨(A i).val,(A i).property,mark i⟩

theorem encode_nine_choose_sevens
    (F : Finset (Finset V)) (U : Finset V) (K : Finset (Finset V)) (k : ℕ)
    (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hn8 : ∀ A ∈ F, A.card ≠ 8) (hK : K.card = k) (hk : k ≤ 4)
    (hKF : ∀ A ∈ K, A ∈ F ∧ A.card = 7) :
    ∃ enc : Finset V → ℕ,
      (∀ A ∈ F, enc A < 512) ∧
      (∀ A ∈ F, width (enc A) = A.card) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      K.image enc = (range k).image nineSeven := by
  obtain ⟨enc,lim,rank,_,join,inj,image⟩ :=
    encode_nine_choose_sevens_full F U K k hU hsub hu hn8 hK hk hKF
  exact ⟨enc,fun A _ => lim A,fun A ha => rank A (hsub A ha),join,inj,image⟩

#print axioms encode_nine_choose_sevens_full
#print axioms encode_nine_choose_sevens
end UnionClosedBoundary
