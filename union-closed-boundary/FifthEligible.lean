import FifthDeficit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

open scoped Classical in
/-- An outsider eligible to belong to a maximally deficient triple. The
test is stated directly in terms of the family, without a chosen core map. -/
noncomputable def EligibleOutsiders (C : Finset (Finset V)) (k l : V) : Finset V :=
  ((univ.erase k).erase l).filter fun i => ∃ S : Finset V, IsCore C i S ∧ S ⊆ {i,l}

omit [Fintype V] in
private theorem card_insert_image_of_absent (A : Finset (Finset V)) (a : V)
    (ha : ∀ S ∈ A, a ∉ S) : (A.image (insert a)).card = A.card := by
  apply card_image_of_injOn
  intro S hs T ht e
  simpa only [erase_insert (ha S hs),erase_insert (ha T ht)] using congrArg (erase · a) e

theorem two_window_cards (k l : V) (ne : k ≠ l) :
    let W := (univ : Finset V).powersetCard 5
    (((W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T)).card =
      (Fintype.card V - 2).choose 3) ∧
    (((W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T)).card =
      (Fintype.card V - 2).choose 4) := by
  classical
  let U := (univ : Finset V).erase k
  let B := U.erase l
  have lu : l ∈ U := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have cardB : B.card = Fintype.card V - 2 := by
    simp only [B,U,card_erase_of_mem lu,card_erase_of_mem (mem_univ k),card_univ]
    omega
  have noU (T : Finset V) (hT : T ∈ U.powersetCard 4) : k ∉ T :=
    fun h => not_mem_erase _ _ ((mem_powersetCard.mp hT).1 h)
  dsimp only
  rw [window_mem _ _ (mem_univ k) 4]
  constructor
  · change (((U.powersetCard 4).image (insert k)).filter _).card = _
    rw [filter_image]
    simp only [Function.comp_apply,mem_insert,ne.symm,false_or]
    rw [card_insert_image_of_absent _ _ (fun T hT => noU T (mem_filter.mp hT).1)]
    rw [window_mem U l lu 3,card_insert_image_of_absent]
    · rw [card_powersetCard,cardB]
    · intro T hT ht
      exact not_mem_erase _ _ ((mem_powersetCard.mp hT).1 ht)
  · change (((U.powersetCard 4).image (insert k)).filter _).card = _
    rw [filter_image]
    simp only [Function.comp_apply,mem_insert,ne.symm,false_or]
    rw [card_insert_image_of_absent _ _ (fun T hT => noU T (mem_filter.mp hT).1)]
    rw [window_not_mem,card_powersetCard,cardB]

open scoped Classical in
/-- Triangles in the compatibility graph on eligible outsiders. Two
outsiders are compatible when neither of their joint avoiding patterns
(the pair alone or with the prerequisite) occurs. -/
noncomputable def CompatibleTriples (C : Finset (Finset V)) (k l : V) : Finset (Finset V) :=
  ((EligibleOutsiders C k l).powersetCard 3).filter fun R =>
    ∀ i ∈ R, ∀ j ∈ R, i ≠ j →
      ({i,j} : Finset V) ∉ C ∧ (insert l ({i,j} : Finset V)) ∉ C

open scoped Classical in
/-- Removing the pair sends every maximal-deficit window to a triangle
of the compatibility graph. -/
theorem heavy_windows_compatible_image
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i) :
    let W := (univ : Finset V).powersetCard 5
    let H := ((W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T)).filter
      (fun T => SaturatedPair C k l T ∧ (contains C k T).card = 5)
    H.image (fun T => (T.erase k).erase l) ⊆ CompatibleTriples C k l := by
  classical
  let W := (univ : Finset V).powersetCard 5
  let H := ((W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T)).filter
    (fun T => SaturatedPair C k l T ∧ (contains C k T).card = 5)
  let f : Finset V → Finset V := fun T => (T.erase k).erase l
  have facts (T : Finset V) (hT : T ∈ H) : T ∈ W ∧ k ∈ T ∧ l ∈ T ∧
      SaturatedPair C k l T ∧ (contains C k T).card = 5 := by
    obtain ⟨ab,c,d⟩ := mem_filter.mp hT
    obtain ⟨a,b'⟩ := mem_filter.mp ab
    obtain ⟨wt,kt⟩ := mem_filter.mp a
    exact ⟨wt,kt,b',c,d⟩
  change H.image f ⊆ _
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  obtain ⟨wt,kt,lt,sat,co⟩ := facts T hT
  have cardT := (mem_powersetCard.mp wt).2
  have lTk : l ∈ T.erase k := mem_erase.mpr ⟨ne.symm,lt⟩
  have cardf : (f T).card = 3 := by
    dsimp [f]
    rw [card_erase_of_mem lTk,card_erase_of_mem kt,cardT]
  have om : 8 ≤ (omits C k T).card := by
    let A := ((f T).powerset.image (insert l)).image (insert k)
    have noL (S : Finset V) (hS : S ∈ (f T).powerset) : l ∉ S :=
      fun h => not_mem_erase _ _ ((mem_powerset.mp hS) h)
    have noK (S : Finset V) (hS : S ∈ (f T).powerset.image (insert l)) : k ∉ S := by
      obtain ⟨R,hR,rfl⟩ := mem_image.mp hS
      intro hk
      exact (mem_insert.mp hk).elim ne
        (fun h => not_mem_erase _ _ (erase_subset _ _ ((mem_powerset.mp hR) h)))
    have cardA : A.card = 8 := by
      dsimp [A]
      rw [card_insert_image_of_absent _ _ noK,card_insert_image_of_absent _ _ noL,
        card_powerset,cardf]
      decide
    rw [← cardA]
    apply card_le_card
    intro S hS
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hS
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hP
    have sub : insert k (insert l R) ⊆ T :=
      insert_subset_iff.mpr ⟨kt,insert_subset_iff.mpr
        ⟨lt,((mem_powerset.mp hR).trans (erase_subset _ _)).trans (erase_subset _ _)⟩⟩
    exact mem_filter.mpr ⟨sat _ sub (by simp) (by simp),sub,by simp⟩
  have worst : (contains C k T).card + 3 ≤ (omits C k T).card := by rwa [co]
  have facts := asymmetric_five_worst C bot K core k l ne pair single out T
    cardT.le kt lt worst
  have eligible := facts.2.2.2.2.1
  have exactAvoid := facts.2.2.2.2.2
  change (f T) ∈ CompatibleTriples C k l
  apply mem_filter.mpr
  constructor
  · refine mem_powersetCard.mpr ⟨?_,cardf⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hi).1,
      mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hi).2).1,mem_univ _⟩⟩,K i,core i,eligible i hi⟩
  · have outside (i : V) (hi : i ∈ f T) : i ≠ k ∧ i ≠ l ∧ i ∈ T := by
      obtain ⟨il,ht⟩ := mem_erase.mp hi
      obtain ⟨ik,it⟩ := mem_erase.mp ht
      exact ⟨ik,il,it⟩
    intro i hi j hj nij
    obtain ⟨ik,il,it⟩ := outside i hi
    obtain ⟨jk,jl,jt⟩ := outside j hj
    have forbid (S : Finset V) (sT : S ⊆ T) (sk : k ∉ S)
        (si : i ∈ S) (sj : j ∈ S) : S ∉ C := by
      intro hs
      have ms : S ∈ contains C k T := mem_filter.mpr ⟨hs,sT,sk⟩
      rw [exactAvoid] at ms
      rcases mem_insert.mp ms with e | h
      · exact not_mem_empty i (e ▸ si)
      rcases mem_insert.mp h with e | h
      · exact il (mem_singleton.mp (e ▸ si))
      obtain ⟨a,ha,eq⟩ := mem_image.mp h
      have sco := eligible a ha
      have ia : i = a := (mem_insert.mp (sco (eq.symm ▸ si))).resolve_right
        (fun e => il (mem_singleton.mp e))
      have ja : j = a := (mem_insert.mp (sco (eq.symm ▸ sj))).resolve_right
        (fun e => jl (mem_singleton.mp e))
      exact nij (ia.trans ja.symm)
    have pT : ({i,j} : Finset V) ⊆ T :=
      insert_subset_iff.mpr ⟨it,singleton_subset_iff.mpr jt⟩
    exact ⟨forbid _ pT (by simp [Ne.symm ik,Ne.symm jk]) (by simp) (by simp),
      forbid _ (insert_subset_iff.mpr ⟨lt,pT⟩)
        (by simp [ne,Ne.symm ik,Ne.symm jk]) (by simp) (by simp)⟩

open scoped Classical in
/-- Bound the number of maximally deficient windows by triples on the
eligible outsider set, by deleting the common pair. -/
theorem heavy_windows_card
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i) :
    let W := (univ : Finset V).powersetCard 5
    ((((W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T)).filter
      (fun T => SaturatedPair C k l T ∧ (contains C k T).card = 5)).card ≤
      (EligibleOutsiders C k l).card.choose 3) := by
  classical
  let W := (univ : Finset V).powersetCard 5
  let H := ((W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T)).filter
    (fun T => SaturatedPair C k l T ∧ (contains C k T).card = 5)
  let f : Finset V → Finset V := fun T => (T.erase k).erase l
  have facts (T : Finset V) (hT : T ∈ H) : T ∈ W ∧ k ∈ T ∧ l ∈ T ∧
      SaturatedPair C k l T ∧ (contains C k T).card = 5 := by
    obtain ⟨ab,c,d⟩ := mem_filter.mp hT
    obtain ⟨a,b'⟩ := mem_filter.mp ab
    obtain ⟨wt,kt⟩ := mem_filter.mp a
    exact ⟨wt,kt,b',c,d⟩
  have restore (T : Finset V) (hT : T ∈ H) : insert k (insert l (f T)) = T := by
    have lt : l ∈ T.erase k := mem_erase.mpr ⟨ne.symm,(facts T hT).2.2.1⟩
    dsimp [f]
    rw [insert_erase lt, insert_erase (facts T hT).2.1]
  have inj : Set.InjOn f (↑H : Set (Finset V)) := by
    intro S hS T hT eq
    change S ∈ H at hS
    change T ∈ H at hT
    rw [← restore S hS, ← restore T hT, eq]
  have inc : H.image f ⊆ (EligibleOutsiders C k l).powersetCard 3 :=
    (heavy_windows_compatible_image C bot K core k l ne pair single out).trans
      (filter_subset _ _)
  change H.card ≤ _
  rw [← card_image_of_injOn inj,← card_powersetCard]
  exact card_le_card inc

#print axioms heavy_windows_compatible_image
#print axioms heavy_windows_card

open scoped Classical in
/-- The uniform loss budget depends on how many outsiders could actually
occur in the worst triples, rather than charging every triple three. -/
theorem uniform_eligible_budget
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i) (c : ℝ) (nc : 0 ≤ c)
    (bound : 2 * (Fintype.card V - 2).choose 3 + (EligibleOutsiders C k l).card.choose 3
      ≤ (Fintype.card V - 2).choose 4) :
    RefinedPairBudget C k l ((univ : Finset V).powersetCard 5) (fun _ => c) := by
  classical
  let W := (univ : Finset V).powersetCard 5
  let A := (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T)
  let D := (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T)
  let H := A.filter (fun T => SaturatedPair C k l T ∧ (contains C k T).card = 5)
  let B := A.filter (fun T => 6 ≤ (omits C k T).card)
  change 2 * (∑ _ ∈ B, c) + (∑ _ ∈ H, c) ≤ ∑ _ ∈ D, c
  have ca : A.card = (Fintype.card V - 2).choose 3 := (two_window_cards k l ne).1
  have cd : D.card = (Fintype.card V - 2).choose 4 := (two_window_cards k l ne).2
  have ch : H.card ≤ (EligibleOutsiders C k l).card.choose 3 :=
    heavy_windows_card C bot K core k l ne pair single out
  have cb : B.card ≤ (Fintype.card V - 2).choose 3 :=
    (card_filter_le _ _).trans ca.le
  have cnt : 2 * B.card + H.card ≤ D.card := by
    rw [cd]
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 cb) ch).trans bound
  have cast : (2 : ℝ) * B.card + H.card ≤ D.card := by exact_mod_cast cnt
  simp only [sum_const,nsmul_eq_mul]
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right cast nc

/-- Exact equal-weight degree-`n-5` inequality with the eligibility
bound. The structural condition is only needed when asymmetric pairs
remain after the pointwise and symmetric cases. -/
theorem phan_fifth_uniform_eligible [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V) (x : ℝ) (nx : 0 ≤ x)
    (select : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧ IsCore (F.image compl) l {l} ∧
        2 * (Fintype.card V - 2).choose 3 + (EligibleOutsiders (F.image compl) k l).card.choose 3
          ≤ (Fintype.card V - 2).choose 4) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ _i ∈ B, x) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ _i ∈ B, x := by
  classical
  apply phan_fifth_refined_core_budget F top cl m degree (fun _ => x) (fun _ => nx)
  intro hex
  obtain ⟨k,l,ne,hk,hl,bound⟩ := select hex
  refine ⟨k,l,ne,hk,hl,fun K core pair single out => ?_⟩
  have bot : ∅ ∈ F.image compl := mem_image.mpr ⟨univ,top,compl_univ⟩
  let W := (univ : Finset V).powersetCard 5
  have hw (T : Finset V) (hT : T ∈ W) : (∏ _i ∈ Tᶜ, x) = x^m := by
    have hTc : Tᶜ.card = m := by
      rw [card_compl,(mem_powersetCard.mp hT).2]
      omega
    simp [hTc]
  have budget := uniform_eligible_budget (F.image compl) bot K core k l ne pair single out
    (x^m) (pow_nonneg nx _) bound
  let A := (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T)
  let D := (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T)
  let H := A.filter (fun T => SaturatedPair (F.image compl) k l T ∧
    (contains (F.image compl) k T).card = 5)
  let B := A.filter (fun T => 6 ≤ (omits (F.image compl) k T).card)
  change 2 * (∑ T ∈ B, ∏ _i ∈ Tᶜ, x) + (∑ T ∈ H, ∏ _i ∈ Tᶜ, x) ≤
    (∑ T ∈ D, ∏ _i ∈ Tᶜ, x)
  have subA : A ⊆ W := (filter_subset _ _).trans (filter_subset _ _)
  have subD : D ⊆ W := (filter_subset _ _).trans (filter_subset _ _)
  rw [sum_congr rfl (fun _ ht => hw _ (subA ((filter_subset _ _) ht))),
    sum_congr rfl (fun _ ht => hw _ (subA ((filter_subset _ _) ht))),
    sum_congr rfl (fun _ ht => hw _ (subD ht))]
  exact budget

/-- At most two eligible outsiders remove the third unit globally.
The elementary binomial ratio then gives the order-13 threshold. -/
theorem phan_fifth_uniform_eligible_small [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (large : 13 ≤ Fintype.card V)
    (m : ℕ) (degree : m + 5 = Fintype.card V) (x : ℝ) (nx : 0 ≤ x)
    (select : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧ IsCore (F.image compl) l {l} ∧
        (EligibleOutsiders (F.image compl) k l).card ≤ 2) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ _i ∈ B, x) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ _i ∈ B, x := by
  apply phan_fifth_uniform_eligible F top cl m degree x nx
  intro hex
  obtain ⟨k,l,ne,hk,hl,small⟩ := select hex
  refine ⟨k,l,ne,hk,hl,?_⟩
  rw [Nat.choose_eq_zero_of_lt (show (EligibleOutsiders (F.image compl) k l).card < 3 by omega),
    add_zero]
  let b := Fintype.card V - 2
  change 2 * b.choose 3 ≤ b.choose 4
  have e := Nat.choose_succ_right_eq b 3
  change b.choose 4 * 4 = b.choose 3 * (b - 3) at e
  have h := Nat.mul_le_mul_left (b.choose 3) (show 8 ≤ b - 3 by dsimp [b]; omega)
  omega

#print axioms uniform_eligible_budget
#print axioms phan_fifth_uniform_eligible
#print axioms phan_fifth_uniform_eligible_small

end UnionClosedBoundary
