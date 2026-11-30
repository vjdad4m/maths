import CardinalityNineIntervals

namespace UnionClosedBoundary.NineMask
open Finset

theorem interval_subinterval {a n b m : ℕ} (h : a ≤ b) (e : b+m ≤ a+n) :
    interval b m ⊆ interval a n := by
  intro i hi
  obtain ⟨_,lo,up⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩

theorem interval_split_bits (lo a b : ℕ) (h : lo+a+b ≤ 9) :
    ((((2^a-1) <<< lo) ||| ((2^b-1) <<< (lo+a)))) = ((2^(a+b)-1) <<< lo) := by
  have e : interval lo a ∪ interval (lo+a) b = interval lo (a+b) := by
    ext i
    simp only [interval,mem_union,mem_filter,mem_univ,true_and]
    omega
  have f := congrArg bits e
  rw [bits_union,interval_bits lo a (by omega),interval_bits (lo+a) b (by omega),
    interval_bits lo (a+b) (by omega)] at f
  exact f

def subOffset (lo a : ℕ) (side : Bool) : ℕ := if side then lo else lo+a
def subLength (n a : ℕ) (side : Bool) : ℕ := if side then a else n-a

end UnionClosedBoundary.NineMask

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 7500 in
/-- Within each of finitely many canonical lanes, put the first anchor
in a prefix, then independently put the second anchor at the start of
both halves. This gives an exact nested normalization. -/
theorem encode_nine_nested_region_anchors
    {I : Type*} [Fintype I]
    (U S P : Finset V) (hU : U.card = 9)
    (G : I → Finset V) (start length : I → ℕ)
    (cover : ∀ i, G i ⊆ U)
    (dg : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (dslots : ∀ i j, i ≠ j → Disjoint (interval (start i) (length i)) (interval (start j) (length j)))
    (sizes : ∀ i, (G i).card = length i) (bounds : ∀ i, start i + length i ≤ 9) :
    let a (i : I) := (G i ∩ S).card
    let C (i : I) (b : Bool) := if b then G i ∩ S else G i \ S
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ x < 512, ∃ A ⊆ U, enc A = x) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A B, enc (A ∩ B) = enc A &&& enc B) ∧
      (∀ i, enc (G i) = (2^(length i)-1) <<< start i) ∧
      (∀ i, enc (G i ∩ S) = (2^(a i)-1) <<< start i) ∧
      (∀ i (b : Bool), enc ((C i b) ∩ P) = (2^((C i b) ∩ P).card-1) <<< subOffset (start i) (a i) b) := by
  classical
  let a (i : I) := (G i ∩ S).card
  let C (i : I) (b : Bool) := if b then G i ∩ S else G i \ S
  let H (u : I × Bool) := C u.1 u.2
  let l (u : I × Bool) := subOffset (start u.1) (a u.1) u.2
  let n (u : I × Bool) := subLength (length u.1) (a u.1) u.2
  have le (i : I) : a i ≤ length i := (card_le_card inter_subset_left).trans_eq (sizes i)
  have HG (u : I × Bool) : H u ⊆ G u.1 := by
    obtain ⟨i,b⟩ := u
    cases b
    · exact sdiff_subset
    · exact inter_subset_left
  have cs (u : I × Bool) : (H u).card = n u := by
    obtain ⟨i,b⟩ := u
    cases b
    · change (G i \ S).card = length i-a i
      have e : G i \ S = G i \ (G i ∩ S) := by ext x; simp
      rw [e,card_sdiff_of_subset inter_subset_left,sizes i]
    · rfl
  have hstart (u : I × Bool) : start u.1 ≤ l u := by
    obtain ⟨i,b⟩ := u
    cases b <;> simp [l,subOffset]
  have hEnd (u : I × Bool) : l u + n u ≤ start u.1+length u.1 := by
    obtain ⟨i,b⟩ := u
    have e := le i
    cases b <;> simp [l,n,subOffset,subLength] <;> omega
  have dH (u v : I × Bool) (ne : u ≠ v) : Disjoint (H u) (H v) := by
    obtain ⟨i,b⟩ := u
    obtain ⟨j,c⟩ := v
    by_cases e : i = j
    · subst j
      cases b <;> cases c
      all_goals try exact False.elim (ne rfl)
      · exact Finset.disjoint_left.mpr (fun _ hb hc => (mem_sdiff.mp hb).2 (mem_inter.mp hc).2)
      · exact Finset.disjoint_left.mpr (fun _ hb hc => (mem_sdiff.mp hc).2 (mem_inter.mp hb).2)
    · exact (dg _ _ e).mono (HG _) (HG _)
  have dI (u v : I × Bool) (ne : u ≠ v) :
      Disjoint (interval (l u) (n u)) (interval (l v) (n v)) := by
    obtain ⟨i,b⟩ := u
    obtain ⟨j,c⟩ := v
    by_cases e : i = j
    · subst j
      cases b <;> cases c
      all_goals try exact False.elim (ne rfl)
      · exact (interval_disjoint (show start i+a i ≤ start i+a i from le_rfl)).symm
      · exact interval_disjoint (show start i+a i ≤ start i+a i from le_rfl)
    · exact (dslots _ _ e).mono (interval_subinterval (hstart _) (hEnd _)) (interval_subinterval (hstart _) (hEnd _))
  have hb (u : I × Bool) : l u+n u ≤ 9 := (hEnd u).trans (bounds _)
  have cP (u : I × Bool) : (H u ∩ P).card ≤ n u :=
    (card_le_card inter_subset_left).trans_eq (cs u)
  have pLen (u : I × Bool) : l u+(H u ∩ P).card ≤ 9 :=
    (Nat.add_le_add_left (cP u) _).trans (hb u)
  obtain ⟨f,lim,rank,surj,join,inj,inter,fH,fP⟩ := encode_nine_regions_and_marks U P hU
    H (fun u => interval (l u) (n u)) (fun u => interval (l u) (H u ∩ P).card)
    (fun u => (HG u).trans (cover _)) dH dI (fun u => interval_prefix (cP u))
    (fun u => (cs u).trans (interval_card _ _ (hb u)).symm) (fun u => (interval_card _ _ (pLen u)).symm)
  have slab (u : I × Bool) : f (H u) = (2^(n u)-1) <<< (l u) :=
    (fH _).trans (interval_bits _ _ (hb u))
  have part (i : I) : f (G i ∩ S) = (2^(a i)-1) <<< start i := slab (i,true)
  refine ⟨f,lim,rank,surj,join,inj,inter,?_,part,?_⟩
  · intro i
    have e : G i = (G i ∩ S) ∪ (G i \ S) := by ext x; simp; tauto
    have r : f (G i \ S) = (2^(length i-a i)-1) <<< (start i+a i) := slab (i,false)
    rw [e,join,part,r]
    have h : a i + (length i-a i) = length i := by have := le i; omega
    have x := interval_split_bits (start i) (a i) (length i-a i) (by have := bounds i; omega)
    rw [h] at x
    exact x
  · intro i b
    exact (fP (i,b)).trans (interval_bits _ _ (pLen (i,b)))

#print axioms encode_nine_nested_region_anchors
end UnionClosedBoundary
