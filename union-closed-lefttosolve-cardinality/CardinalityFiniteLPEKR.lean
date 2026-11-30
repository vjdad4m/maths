import CardinalityFiniteUnionClique
import CardinalityCommonUnionEKR

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxHeartbeats 1600000

def commonEKRCoeff (C : Finset ℕ) (u k j : ℕ) : ℤ :=
  (if j∈C then 1 else 0) - ((C.card:ℤ)-(k:ℤ))*indicator u j

theorem lpEval_commonEKRCoeff {n : ℕ} (C : Finset ℕ) (u k : ℕ) (v : ℕ → ℤ)
    (hu : u < 2^n) (bound : ∀ a∈C, a<2^n) :
    lpEval n v (commonEKRCoeff C u k) =
      (∑ a ∈ C, v a) - ((C.card:ℤ)-(k:ℤ))*v u := by
  classical
  have ec : (range (2^n)).filter (· ∈ C) = C := by
    ext a
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun h => ⟨bound a h,h⟩⟩
  have es : (∑ j ∈ range (2^n), (if j∈C then (1:ℤ) else 0) * v j) =
      ∑ a ∈ C, v a := by
    simp only [ite_mul,one_mul,zero_mul]
    rw [← sum_filter,ec]
  have eu : (∑ j ∈ range (2^n), indicator u j * v j) = v u := by
    simp only [indicator,ite_mul,one_mul,zero_mul]
    rw [sum_ite_eq,if_pos (mem_range.mpr hu)]
  unfold lpEval commonEKRCoeff
  simp only [sub_mul,mul_assoc,sum_sub_distrib,es,←mul_sum,eu]

/-- A whole uniform layer below a common missing union can be bounded by
Erdős–Ko–Rado, even if that layer is not itself a clique. -/
theorem lpCommonEKR_rowValid {n s H S} (M : ShapeLPModel n s H S)
    (C : Finset ℕ) (u r : ℕ) (hu : u<2^n)
    (hr : r≤rank n u/2)
    (hC : ∀ a∈C, a<2^n ∧ a|||u=u ∧ rank n a+r=rank n u) :
    lpEval n M.v (commonEKRCoeff C u ((rank n u-1).choose (r-1))) ≤
      ((rank n u-1).choose (r-1):ℤ) := by
  classical
  rw [lpEval_commonEKRCoeff C u _ M.v hu (fun a ah => (hC a ah).1)]
  rcases M.binary u with h | h
  · rw [h,mul_zero,sub_zero]
    let P := (range (2^n)).filter (fun a => M.v a=1)
    let F := P.image (decode n)
    let G := C.filter (fun a => M.v a=1)
    let U := decode n u
    have fmem (a : ℕ) (b : a<2^n) : decode n a∈F ↔ M.v a=1 := by
      constructor
      · intro af
        obtain ⟨x,xP,e⟩ := mem_image.mp af
        obtain ⟨lt,one⟩ := mem_filter.mp xP
        have xeq : x=a := by
          simpa only [code_decode n x (mem_range.mp lt),code_decode n a b] using congrArg code e
        exact xeq ▸ one
      · intro one
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr b,one⟩)
    have un : U∉F := by
      intro uF
      have one := (fmem u hu).mp uF
      omega
    have cl : ∀ A∈F,∀ B∈F,A∪B∈F := by
      intro A aF B bF
      obtain ⟨a,aP,rfl⟩ := mem_image.mp aF
      obtain ⟨b,bP,rfl⟩ := mem_image.mp bF
      obtain ⟨al,aa⟩ := mem_filter.mp aP
      obtain ⟨bl,bb⟩ := mem_filter.mp bP
      have aL := mem_range.mp al
      have bL := mem_range.mp bl
      have bU : a|||b<2^n := Nat.or_lt_two_pow aL bL
      rw [←decode_union]
      apply (fmem _ bU).mpr
      have ge := M.closed a b aL bL
      rcases M.binary (a|||b) with r|r <;> omega
    have Gsub : G.image (decode n) ⊆ F.filter (fun A => A⊆U ∧ (U\A).card=r) := by
      intro A ag
      obtain ⟨a,g,rfl⟩ := mem_image.mp ag
      obtain ⟨c,am⟩ := mem_filter.mp g
      obtain ⟨aL,aeq,ar⟩ := hC a c
      have s : decode n a⊆U :=
        Finset.union_eq_right.mp (by rw [←decode_union,aeq])
      exact mem_filter.mpr ⟨(fmem a aL).mpr am,s,by
        rw [card_sdiff_of_subset s]
        change rank n u-rank n a=r
        omega⟩
    have count : G.card≤(U.card-1).choose (r-1) := by
      have inj : Set.InjOn (decode n) G := by
        intro a ag b bg same
        have aL := (hC a (mem_filter.mp ag).1).1
        have bL := (hC b (mem_filter.mp bg).1).1
        simpa only [code_decode n a aL,code_decode n b bL] using congrArg code same
      have inc := card_le_card Gsub
      rw [card_image_of_injOn inj] at inc
      exact inc.trans (common_union_ekr_bound F U cl un r hr)
    have s : (∑ a∈C,M.v a)=(G.card:ℤ) := by
      calc
        (∑ a∈C,M.v a) = ∑ a∈C,if M.v a=1 then (1:ℤ) else 0 := by
          apply sum_congr rfl
          intro a _
          rcases M.binary a with q|q <;> simp [q]
        _ = (G.card:ℤ) := Finset.sum_boole _ _
    rw [s]
    exact_mod_cast count
  · rw [h,mul_one]
    have le : ∑ a∈C,M.v a≤(C.card:ℤ) := by
      calc
        _ ≤ ∑ _∈C,(1:ℤ) := sum_le_sum (fun a _ => by rcases M.binary a with s|s <;> omega)
        _ = (C.card:ℤ) := by simp
    omega

#print axioms lpCommonEKR_rowValid
end UnionClosedBoundary.FiniteMask
