import CardinalityMaskTransport

namespace UnionClosedBoundary
open Finset

/-- On a branch, a known active input may be joined to any other
active input. This permits credit edges not valid for arbitrary inputs. -/
def closedMaskReach (Known : Finset ℕ) (x : ℕ) : Finset ℕ :=
  insert x (Known∪Known.image (fun k => x|||k))

theorem conditional_mask_transport
    (I Allowed Known M Board : Finset ℕ) (w : ℕ→ℤ)
    (allowed : I⊆Allowed) (known : Known⊆I) (cl : ∀ a∈I,∀ b∈I,a|||b∈I)
    (covers : maskUnionProduct Allowed M⊆Board)
    (E : Finset (LocalCreditEdge ℕ))
    (rows : ∀ a∈Board,signedImageDeficit (w a)≤outgoingCredit E a)
    (cols : ∀ a∈Board,incomingCredit E a≤max 0 (w a))
    (edges : ∀ e∈E,∀ x∈Allowed, e.source∈M.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach Known x) M) :
    0≤∑ a∈maskUnionProduct I M,w a := by
  classical
  let Z := maskUnionProduct I M
  have sub : Z⊆Board := by
    intro u hu
    obtain ⟨x,xi,m,mm,e⟩ := mem_maskUnionProduct.mp hu
    exact covers (mem_maskUnionProduct.mpr ⟨x,allowed xi,m,mm,e⟩)
  apply sparse_transport_budget Board Z sub w E rows cols
  intro e he hf
  obtain ⟨x,hx,b,hb,h⟩ := mem_maskUnionProduct.mp hf
  have go := edges e he x (allowed hx) (mem_image.mpr ⟨b,hb,h⟩)
  obtain ⟨u,uh,m,mm,te⟩ := mem_maskUnionProduct.mp go
  have inI : u∈I := by
    rcases mem_insert.mp uh with rfl|rs
    · exact hx
    · rcases mem_union.mp rs with r|r
      · exact known r
      · obtain ⟨k,kk,rfl⟩ := mem_image.mp r
        exact cl _ hx _ (known kk)
  exact mem_maskUnionProduct.mpr ⟨u,inI,m,mm,te⟩

/-- Lift a Boolean-mask theorem for union-closed local gate families
to a theorem on ordinary finite sets. -/
theorem local_mask_law_of_closed_inputs
    (n g : ℕ) (M : Finset ℕ) (w : Finset (Fin n)→ℤ) (gn : g≤n)
    (mbound : ∀ a∈M,a<2^n)
    (maskLaw : ∀ I : Finset ℕ,I⊆range (2^g) →
      (∀ a∈I,∀ b∈I,a|||b∈I) →
      0≤∑ a∈maskUnionProduct I M,w (decodeSubset n a))
    (J : Finset (Finset (Fin n))) (inputs : J⊆(range (2^g)).image (decodeSubset n))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J) :
    0≤∑ A∈disjointFamilyProduct J (M.image (decodeSubset n)),w A := by
  classical
  let I := (range (2^g)).filter (fun a => decodeSubset n a∈J)
  let Z := maskUnionProduct I M
  have H : I.image (decodeSubset n)=J := by
    ext A
    constructor
    · intro a
      obtain ⟨x,h,rfl⟩ := mem_image.mp a
      exact (mem_filter.mp h).2
    · intro a
      obtain ⟨x,h,e⟩ := mem_image.mp (inputs a)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨h,e.symm ▸ a⟩,e⟩
  have l : ∀ a∈I,∀ b∈I,a|||b∈I := by
    intro a ha b hb
    obtain ⟨ar,aj⟩ := mem_filter.mp ha
    obtain ⟨br,bj⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.or_lt_two_pow (mem_range.mp ar) (mem_range.mp br)),?_⟩
    rw [decodeSubset_or]
    exact cl _ aj _ bj
  have bound : ∀ a∈Z,a<2^n := by
    intro a h
    obtain ⟨x,xi,b,bm,rfl⟩ := mem_maskUnionProduct.mp h
    have q := mem_range.mp (mem_filter.mp xi).1
    exact Nat.or_lt_two_pow (q.trans_le (Nat.pow_le_pow_right (by decide : 0<2) gn)) (mbound b bm)
  have f : Set.InjOn (decodeSubset n) (↑Z : Set ℕ) :=
    (decodeSubset_inj_below n).mono (by intro a h; exact bound a h)
  rw [←H,←decode_mask_product]
  change 0≤∑ A∈Z.image (decodeSubset n),w A
  rw [sum_image f]
  exact maskLaw I (filter_subset _ _) l

#print axioms conditional_mask_transport
#print axioms local_mask_law_of_closed_inputs
end UnionClosedBoundary
