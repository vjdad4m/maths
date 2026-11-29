import FifthEligible

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

open scoped Classical in
/-- A sufficient budget written using the weighted triangles of the
compatibility graph. Every window containing the pair is charged two,
and only compatible triples can be charged a third unit. -/
def CompatiblePairBudget (C : Finset (Finset V)) (k l : V)
    (w : Finset V → ℝ) : Prop :=
  let A := ((univ : Finset V).powersetCard 5).filter (fun T => k ∈ T)
  2 * (∑ T ∈ A.filter (fun T => l ∈ T), w T) +
      (∑ R ∈ CompatibleTriples C k l, w (insert k (insert l R))) ≤
    ∑ T ∈ A.filter (fun T => l ∉ T), w T

open scoped Classical in
theorem compatible_budget_implies_refined
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i)
    (w : Finset V → ℝ) (nw : ∀ T, 0 ≤ w T) (budget : CompatiblePairBudget C k l w) :
    RefinedPairBudget C k l ((univ : Finset V).powersetCard 5) w := by
  classical
  let W := (univ : Finset V).powersetCard 5
  let A := (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T)
  let D := (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T)
  let H := A.filter (fun T => SaturatedPair C k l T ∧ (contains C k T).card = 5)
  let B := A.filter (fun T => 6 ≤ (omits C k T).card)
  let f : Finset V → Finset V := fun T => (T.erase k).erase l
  let g : Finset V → Finset V := fun R => insert k (insert l R)
  change 2 * (∑ T ∈ A, w T) + (∑ R ∈ CompatibleTriples C k l, w (g R)) ≤
    ∑ T ∈ D, w T at budget
  change 2 * (∑ T ∈ B, w T) + (∑ T ∈ H, w T) ≤ ∑ T ∈ D, w T
  have hd : (∑ T ∈ B, w T) ≤ ∑ T ∈ A, w T :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ => nw T)
  have inc : H.image f ⊆ CompatibleTriples C k l :=
    heavy_windows_compatible_image C bot K core k l ne pair single out
  have restore (T : Finset V) (ht : T ∈ H) : g (f T) = T := by
    have at' : T ∈ A := (mem_filter.mp ht).1
    have lt : l ∈ T := (mem_filter.mp at').2
    have kt : k ∈ T := (mem_filter.mp (mem_filter.mp at').1).2
    dsimp [g,f]
    rw [insert_erase (mem_erase.mpr ⟨ne.symm,lt⟩),insert_erase kt]
  have img : (∑ R ∈ H.image f, w (g R)) = ∑ T ∈ H, w T := by
    rw [sum_image]
    · exact sum_congr rfl (fun T hT => congrArg w (restore T hT))
    · intro S hs T ht e
      calc
        S = g (f S) := (restore S hs).symm
        _ = g (f T) := congrArg g e
        _ = T := restore T ht
  have hh : (∑ T ∈ H, w T) ≤ ∑ R ∈ CompatibleTriples C k l, w (g R) := by
    rw [← img]
    exact sum_le_sum_of_subset_of_nonneg inc (fun R _ _ => nw (g R))
  linarith

/-- A graph-based test for the exact original fifth-degree inequality,
with arbitrary nonnegative product weights. -/
theorem phan_fifth_compatible_budget [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V) (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (select : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧ IsCore (F.image compl) l {l} ∧
        CompatiblePairBudget (F.image compl) k l (fun T => ∏ i ∈ Tᶜ, x i)) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  apply phan_fifth_refined_core_budget F top cl m degree x nx
  intro h
  obtain ⟨k,l,ne,hk,hl,budget⟩ := select h
  have bot : ∅ ∈ F.image compl := mem_image.mpr ⟨univ,top,compl_univ⟩
  exact ⟨k,l,ne,hk,hl,fun K core pair single out =>
    compatible_budget_implies_refined (F.image compl) bot K core k l ne pair single out
      (fun T => ∏ i ∈ Tᶜ, x i) (fun _ => prod_nonneg fun i _ => nx i) budget⟩

#print axioms compatible_budget_implies_refined
#print axioms phan_fifth_compatible_budget

open scoped Classical in
/-- At equal weights, the number of compatible triangles replaces the
previous upper bound using all triples of eligible outsiders. -/
theorem uniform_compatible_budget (C : Finset (Finset V)) (k l : V) (ne : k ≠ l)
    (m : ℕ) (degree : m + 5 = Fintype.card V) (x : ℝ) (nx : 0 ≤ x)
    (bound : 2 * (Fintype.card V - 2).choose 3 + (CompatibleTriples C k l).card
      ≤ (Fintype.card V - 2).choose 4) :
    CompatiblePairBudget C k l (fun T => ∏ _i ∈ Tᶜ, x) := by
  classical
  let W := (univ : Finset V).powersetCard 5
  let A := (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T)
  let D := (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T)
  let H := CompatibleTriples C k l
  let g : Finset V → Finset V := fun R => insert k (insert l R)
  change 2 * (∑ T ∈ A, ∏ _i ∈ Tᶜ, x) + (∑ R ∈ H, ∏ _i ∈ (g R)ᶜ, x) ≤
    (∑ T ∈ D, ∏ _i ∈ Tᶜ, x)
  have w (T : Finset V) (hT : T ∈ W) : (∏ _i ∈ Tᶜ, x) = x^m := by
    have h : Tᶜ.card = m := by
      rw [card_compl,(mem_powersetCard.mp hT).2]
      omega
    simp [h]
  have into (R : Finset V) (hr : R ∈ H) : g R ∈ W := by
    have er : R ∈ (EligibleOutsiders C k l).powersetCard 3 := (mem_filter.mp hr).1
    obtain ⟨sub,rc⟩ := mem_powersetCard.mp er
    have out (i : V) (hi : i ∈ R) : i ≠ l ∧ i ≠ k := by
      have hi' : i ∈ ((univ.erase k).erase l : Finset V) := (mem_filter.mp (sub hi)).1
      exact ⟨(mem_erase.mp hi').1,(mem_erase.mp (mem_erase.mp hi').2).1⟩
    have lh : l ∉ R := fun h => (out l h).1 rfl
    have kh : k ∉ insert l R := fun h => (mem_insert.mp h).elim ne (fun h' => (out k h').2 rfl)
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    dsimp [g]
    rw [card_insert_of_not_mem kh,card_insert_of_not_mem lh,rc]
  have subA : A ⊆ W := (filter_subset _ _).trans (filter_subset _ _)
  have subD : D ⊆ W := (filter_subset _ _).trans (filter_subset _ _)
  rw [sum_congr rfl (fun T ht => w T (subA ht)),
    sum_congr rfl (fun R hr => w (g R) (into R hr)),
    sum_congr rfl (fun T ht => w T (subD ht))]
  have ca : A.card = (Fintype.card V - 2).choose 3 := (two_window_cards k l ne).1
  have cd : D.card = (Fintype.card V - 2).choose 4 := (two_window_cards k l ne).2
  have cnt : 2 * A.card + H.card ≤ D.card := by simpa only [ca,cd] using bound
  have cast : (2 : ℝ) * A.card + H.card ≤ D.card := by exact_mod_cast cnt
  simp only [sum_const,nsmul_eq_mul]
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right cast (pow_nonneg nx _)

/-- Triangle-free compatibility for one suitable pair suffices at
order 13, with no restriction on the number of eligible outsiders. -/
theorem phan_fifth_uniform_triangle_free [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (large : 13 ≤ Fintype.card V)
    (m : ℕ) (degree : m + 5 = Fintype.card V) (x : ℝ) (nx : 0 ≤ x)
    (select : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧ IsCore (F.image compl) l {l} ∧
        CompatibleTriples (F.image compl) k l = ∅) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ _i ∈ B, x) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ _i ∈ B, x := by
  apply phan_fifth_compatible_budget F top cl m degree (fun _ => x) (fun _ => nx)
  intro h
  obtain ⟨k,l,ne,hk,hl,empty⟩ := select h
  refine ⟨k,l,ne,hk,hl,uniform_compatible_budget _ k l ne m degree x nx ?_⟩
  rw [empty,card_empty,add_zero]
  let b := Fintype.card V - 2
  change 2 * b.choose 3 ≤ b.choose 4
  have e := Nat.choose_succ_right_eq b 3
  change b.choose 4 * 4 = b.choose 3 * (b - 3) at e
  have h := Nat.mul_le_mul_left (b.choose 3) (show 8 ≤ b - 3 by dsimp [b]; omega)
  omega

#print axioms uniform_compatible_budget
#print axioms phan_fifth_uniform_triangle_free
end UnionClosedBoundary
