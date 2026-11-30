import CardinalitySparseTransport

namespace UnionClosedBoundary
open Finset

def decodeSubset (n : ℕ) (a : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => a.testBit i.val)

theorem decodeSubset_or (n a b : ℕ) :
    decodeSubset n (a|||b)=decodeSubset n a∪decodeSubset n b := by
  ext i
  simp [decodeSubset,Nat.testBit_or]

theorem decodeSubset_inj_below (n : ℕ) :
    Set.InjOn (decodeSubset n) {a | a<2^n} := by
  intro a ha b hb eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<n
  · let j : Fin n := ⟨i,h⟩
    have w : j∈decodeSubset n a ↔ j∈decodeSubset n b := by rw [eq]
    simp only [decodeSubset,mem_filter,mem_univ,true_and] at w
    exact Bool.eq_iff_iff.mpr w
  · have le : n≤i := by omega
    have p := Nat.pow_le_pow_right (by decide : 0<2) le
    change a<2^n at ha
    change b<2^n at hb
    rw [Nat.testBit_lt_two_pow (ha.trans_le p),Nat.testBit_lt_two_pow (hb.trans_le p)]

def maskUnionProduct (G M : Finset ℕ) : Finset ℕ :=
  (G ×ˢ M).image (fun p => p.1|||p.2)

private theorem mem_maskUnionProduct {G M : Finset ℕ} {x : ℕ} :
    x∈maskUnionProduct G M ↔ ∃ a∈G,∃ b∈M,a|||b=x := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,m,eq⟩ := mem_image.mp h
    obtain ⟨ag,bm⟩ := mem_product.mp m
    exact ⟨a,ag,b,bm,eq⟩
  · rintro ⟨a,ag,b,bm,eq⟩
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ag,bm⟩,eq⟩

theorem decode_mask_product (n : ℕ) (G M : Finset ℕ) :
    (maskUnionProduct G M).image (decodeSubset n)=
      disjointFamilyProduct (G.image (decodeSubset n)) (M.image (decodeSubset n)) := by
  ext X
  constructor
  · intro hx
    obtain ⟨v,vm,eq⟩ := mem_image.mp hx
    obtain ⟨a,ag,b,bm,rfl⟩ := mem_maskUnionProduct.mp vm
    exact mem_familyUnionProduct.mpr ⟨decodeSubset n a,mem_image_of_mem _ ag,
      decodeSubset n b,mem_image_of_mem _ bm,(decodeSubset_or n a b).symm.trans eq⟩
  · intro hx
    obtain ⟨A,ag,B,bm,eq⟩ := mem_familyUnionProduct.mp hx
    obtain ⟨a,am,rfl⟩ := mem_image.mp ag
    obtain ⟨b,bq,rfl⟩ := mem_image.mp bm
    exact mem_image.mpr ⟨a|||b,mem_maskUnionProduct.mpr ⟨a,am,b,bq,rfl⟩,
      (decodeSubset_or n a b).trans eq⟩

/-- A certificate checked on numeric masks proves the corresponding
local law for an arbitrary input family. A promoted output is its
union with an internal module member, so it stays present. -/
theorem local_mask_transport_law
    (n : ℕ) (G M Board : Finset ℕ) (w : Finset (Fin n)→ℤ)
    (cover : maskUnionProduct G M⊆Board)
    (bound : ∀ a∈Board,a<2^n)
    (moduleClosed : ∀ a∈M,∀ b∈M,a|||b∈M)
    (E : Finset (LocalCreditEdge ℕ))
    (row : ∀ a∈Board,signedImageDeficit (w (decodeSubset n a))≤outgoingCredit E a)
    (column : ∀ a∈Board,incomingCredit E a≤max 0 (w (decodeSubset n a)))
    (move : ∀ e∈E,∃ b∈M,e.source|||b=e.target)
    (J : Finset (Finset (Fin n))) (inputs : J⊆G.image (decodeSubset n)) :
    0≤∑ A∈disjointFamilyProduct J (M.image (decodeSubset n)),w A := by
  classical
  let I := G.filter (fun a => decodeSubset n a∈J)
  let Z := maskUnionProduct I M
  have H : I.image (decodeSubset n)=J := by
    ext A
    constructor
    · intro am
      obtain ⟨b,bi,rfl⟩ := mem_image.mp am
      exact (mem_filter.mp bi).2
    · intro aj
      obtain ⟨b,bg,eq⟩ := mem_image.mp (inputs aj)
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨bg,eq.symm ▸ aj⟩,eq⟩
  have zsub : Z⊆Board := by
    intro a za
    obtain ⟨x,xi,b,bM,eq⟩ := mem_maskUnionProduct.mp za
    exact cover (mem_maskUnionProduct.mpr ⟨x,(mem_filter.mp xi).1,b,bM,eq⟩)
  have closed : ∀ e∈E,e.source∈Z → e.target∈Z := by
    intro e ee es
    obtain ⟨b,bM,eEq⟩ := move e ee
    obtain ⟨x,xi,a,aM,eq⟩ := mem_maskUnionProduct.mp es
    refine mem_maskUnionProduct.mpr ⟨x,xi,a|||b,moduleClosed a aM b bM,?_⟩
    rw [←Nat.or_assoc,eq,eEq]
  have q := sparse_transport_budget Board Z zsub (fun a => w (decodeSubset n a)) E row column closed
  rw [←H,←decode_mask_product]
  change 0≤∑ A∈Z.image (decodeSubset n),w A
  have i : Set.InjOn (decodeSubset n) (↑Z : Set ℕ) :=
    (decodeSubset_inj_below n).mono (fun _ h => bound _ (zsub h))
  rw [sum_image i]
  exact q

#print axioms local_mask_transport_law
end UnionClosedBoundary
