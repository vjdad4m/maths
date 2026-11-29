import FifthZeros

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The common trace on the zero set, and the trace of patterns whose
only outside element is a specified coordinate. -/
def zeroTrace (C : Finset (Finset V)) (Z : Finset V) : Finset (Finset V) :=
  Z.powerset.filter (fun S => S ∈ C)

def oneOutsideTrace (C : Finset (Finset V)) (Z : Finset V) (i : V) :
    Finset (Finset V) :=
  Z.powerset.filter (fun S => insert i S ∈ C)

theorem mem_zeroTrace {C : Finset (Finset V)} {Z S : Finset V} :
    S ∈ zeroTrace C Z ↔ S ⊆ Z ∧ S ∈ C := by simp [zeroTrace]

theorem mem_oneOutsideTrace {C : Finset (Finset V)} {Z S : Finset V} {i : V} :
    S ∈ oneOutsideTrace C Z i ↔ S ⊆ Z ∧ insert i S ∈ C := by simp [oneOutsideTrace]

theorem zeroTrace_closed (C : Finset (Finset V)) (Z : Finset V)
    (cl : InterClosed C) : InterClosed (zeroTrace C Z) := by
  intro A ha B hb
  obtain ⟨a,ac⟩ := mem_zeroTrace.mp ha
  exact mem_zeroTrace.mpr ⟨inter_subset_left.trans a, cl A ac B (mem_zeroTrace.mp hb).2⟩

theorem oneOutsideTrace_closed (C : Finset (Finset V)) (Z : Finset V)
    (cl : InterClosed C) (i : V) : InterClosed (oneOutsideTrace C Z i) := by
  intro A ha B hb
  obtain ⟨a,ac⟩ := mem_oneOutsideTrace.mp ha
  obtain ⟨_,bc⟩ := mem_oneOutsideTrace.mp hb
  refine mem_oneOutsideTrace.mpr ⟨inter_subset_left.trans a,?_⟩
  have e : insert i A ∩ insert i B = insert i (A ∩ B) := by
    ext j
    simp only [mem_inter,mem_insert]
    tauto
  exact e ▸ cl _ ac _ bc

/-- Two traces are compatible when every cross-intersection falls
back into the common trace. -/
def TraceCompatible (A B D : Finset (Finset V)) : Prop :=
  ∀ S ∈ B, ∀ T ∈ D, S ∩ T ∈ A

theorem zero_one_trace_compatible (C : Finset (Finset V)) (Z : Finset V)
    (cl : InterClosed C) (i : V) (hi : i ∉ Z) :
    TraceCompatible (zeroTrace C Z) (zeroTrace C Z) (oneOutsideTrace C Z i) := by
  intro A ha B hb
  obtain ⟨a,ac⟩ := mem_zeroTrace.mp ha
  obtain ⟨_,bc⟩ := mem_oneOutsideTrace.mp hb
  have e : A ∩ insert i B = A ∩ B := by
    ext j
    simp only [mem_inter,mem_insert]
    constructor
    · rintro ⟨ja,rfl | jb⟩
      · exact (hi (a ja)).elim
      · exact ⟨ja,jb⟩
    · exact fun h => ⟨h.1,Or.inr h.2⟩
  exact mem_zeroTrace.mpr ⟨inter_subset_left.trans a,e ▸ cl _ ac _ bc⟩

theorem distinct_one_trace_compatible (C : Finset (Finset V)) (Z : Finset V)
    (cl : InterClosed C) (i j : V) (hi : i ∉ Z) (hj : j ∉ Z) (ne : i ≠ j) :
    TraceCompatible (zeroTrace C Z) (oneOutsideTrace C Z i) (oneOutsideTrace C Z j) := by
  intro A ha B hb
  obtain ⟨a,ac⟩ := mem_oneOutsideTrace.mp ha
  obtain ⟨b,bc⟩ := mem_oneOutsideTrace.mp hb
  have e : insert i A ∩ insert j B = A ∩ B := by
    ext k
    simp only [mem_inter,mem_insert]
    constructor
    · rintro ⟨rfl | ka,rfl | kb⟩
      · exact (ne rfl).elim
      · exact (hi (b kb)).elim
      · exact (hj (a ka)).elim
      · exact ⟨ka,kb⟩
    · exact fun h => ⟨Or.inr h.1,Or.inr h.2⟩
  exact mem_zeroTrace.mpr ⟨inter_subset_left.trans a,e ▸ cl _ ac _ bc⟩

/-- Exceeding the size of the common trace forces distinct rows in
different outside coordinates. This is needed by the covering search. -/
theorem oneOutsideTrace_ne (C : Finset (Finset V)) (Z : Finset V)
    (cl : InterClosed C) (i j : V) (hi : i ∉ Z) (hj : j ∉ Z) (ne : i ≠ j)
    (larger : (zeroTrace C Z).card < (oneOutsideTrace C Z i).card) :
    oneOutsideTrace C Z i ≠ oneOutsideTrace C Z j := by
  intro e
  have sub : oneOutsideTrace C Z i ⊆ zeroTrace C Z := by
    intro A hA
    have ins := distinct_one_trace_compatible C Z cl i j hi hj ne A hA A (e ▸ hA)
    simpa only [inter_self] using ins
  exact (not_lt_of_ge (card_le_card sub)) larger

def traceScore (k : V) (A : Finset (Finset V)) : ℝ :=
  ∑ S ∈ A, if k ∈ S then -1 else 1

theorem balance_eq_traceScore (C : Finset (Finset V)) (k : V) (T : Finset V) :
    balance C k T = traceScore k (C.filter (fun S => S ⊆ T)) := by
  unfold balance contains omits traceScore
  rw [natCast_card_filter,natCast_card_filter,← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases h : S ⊆ T <;> by_cases m : k ∈ S <;> simp [h,m]

theorem fourZeroTrace_split (C : Finset (Finset V)) (Z : Finset V) (i : V) :
    C.filter (fun S => S ⊆ insert i Z) =
      zeroTrace C Z ∪ (oneOutsideTrace C Z i).image (insert i) := by
  ext S
  constructor
  · intro h
    obtain ⟨sc,sub⟩ := mem_filter.mp h
    by_cases ins : i ∈ S
    · apply mem_union_right
      refine mem_image.mpr ⟨S.erase i,mem_oneOutsideTrace.mpr ⟨?_,?_⟩,insert_erase ins⟩
      · intro z hz
        obtain ⟨ne,hz'⟩ := mem_erase.mp hz
        exact (mem_insert.mp (sub hz')).resolve_left ne
      · simpa [insert_erase ins] using sc
    · apply mem_union_left
      exact mem_zeroTrace.mpr ⟨fun z hz => (mem_insert.mp (sub hz)).resolve_left
        (fun e => ins (e ▸ hz)),sc⟩
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨hs,hc⟩ := mem_zeroTrace.mp h
      exact mem_filter.mpr ⟨hc,fun _ hz => mem_insert_of_mem (hs hz)⟩
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp h
      obtain ⟨as,ac⟩ := mem_oneOutsideTrace.mp hA
      exact mem_filter.mpr ⟨ac,insert_subset_iff.mpr
        ⟨mem_insert_self _ _,fun _ hz => mem_insert_of_mem (as hz)⟩⟩

private theorem trace_disjoint_image (C : Finset (Finset V)) (Z : Finset V) (i : V)
    (hi : i ∉ Z) :
    Disjoint (zeroTrace C Z) ((oneOutsideTrace C Z i).image (insert i)) := by
  rw [Finset.disjoint_left]
  intro S hs ht
  obtain ⟨A,_,rfl⟩ := mem_image.mp ht
  exact hi ((mem_zeroTrace.mp hs).1 (mem_insert_self _ _))

private theorem trace_insert_inj (C : Finset (Finset V)) (Z : Finset V) (i : V)
    (hi : i ∉ Z) : Set.InjOn (insert i) (oneOutsideTrace C Z i : Set (Finset V)) := by
  intro S hs U hu e
  have hS : i ∉ S := fun h => hi ((mem_oneOutsideTrace.mp hs).1 h)
  have hU : i ∉ U := fun h => hi ((mem_oneOutsideTrace.mp hu).1 h)
  simpa only [erase_insert hS,erase_insert hU] using congrArg (fun a : Finset V => a.erase i) e

/-- The edge between the combinatorial trace checker and the actual
five-window balance is an equality. -/
theorem fourZeroTrace_balance (C : Finset (Finset V)) (Z : Finset V) (i k : V)
    (hi : i ∉ Z) (hk : k ≠ i) :
    balance C k (insert i Z) =
      traceScore k (zeroTrace C Z) + traceScore k (oneOutsideTrace C Z i) := by
  rw [balance_eq_traceScore,fourZeroTrace_split C Z i]
  unfold traceScore
  rw [sum_union (trace_disjoint_image C Z i hi),sum_image (trace_insert_inj C Z i hi)]
  congr 1
  apply sum_congr rfl
  intro S _
  simp only [mem_insert,hk,false_or]

theorem fourZeroTrace_outside (C : Finset (Finset V)) (Z : Finset V) (i : V)
    (hi : i ∉ Z) :
    balance C i (insert i Z) =
      ((zeroTrace C Z).card : ℝ) - ((oneOutsideTrace C Z i).card : ℝ) := by
  rw [balance_eq_traceScore,fourZeroTrace_split C Z i]
  unfold traceScore
  rw [sum_union (trace_disjoint_image C Z i hi),sum_image (trace_insert_inj C Z i hi)]
  have h : (∑ S ∈ zeroTrace C Z, if i ∈ S then (-1 : ℝ) else 1) =
      (zeroTrace C Z).card := by
    calc
      _ = ∑ _S ∈ zeroTrace C Z, (1 : ℝ) := by
        apply sum_congr rfl
        intro S hs
        exact if_neg (fun h => hi ((mem_zeroTrace.mp hs).1 h))
      _ = _ := by simp
  rw [h]
  simp [sub_eq_add_neg]

/-- The combinatorial test on the common trace and its compatible
larger rows. This is an explicit hypothesis, not an asserted axiom. -/
def TraceCertificate (Z : Finset V) : Prop :=
  ∀ (A : Finset (Finset V)) (R : Finset (Finset (Finset V))),
    A ⊆ Z.powerset → ∅ ∈ A → InterClosed A →
    (∀ B ∈ R, B ⊆ Z.powerset ∧ InterClosed B ∧ A.card < B.card ∧ TraceCompatible A A B) →
    (∀ B ∈ R, ∀ D ∈ R, B ≠ D → TraceCompatible A B D) →
    ∃ k ∈ Z, ∀ B ∈ R, 0 ≤ traceScore k A + traceScore k B

section Weights
variable [Fintype V]

/-- All nonzero five-window weights are supported on a common
four-element set and exactly one outside coordinate. -/
theorem fourZeros_window (x : V → ℝ) (Z T : Finset V)
    (hz : Z.card = 4) (ht : T.card = 5) (z : ∀ k ∈ Z, x k = 0)
    (nonzero : (∏ k ∈ Tᶜ, x k) ≠ 0) :
    ∃ i, i ∉ Z ∧ T = insert i Z := by
  classical
  have sub : Z ⊆ T := by
    intro k hk
    by_contra h
    exact nonzero (prod_eq_zero (mem_compl.mpr h) (z k hk))
  have one : (T \ Z).card = 1 := by rw [card_sdiff sub,ht,hz]
  obtain ⟨i,ei⟩ := card_eq_one.mp one
  have hi : i ∈ T \ Z := ei.symm ▸ mem_singleton_self i
  refine ⟨i,(mem_sdiff.mp hi).2,?_⟩
  ext k
  constructor
  · intro hk
    by_cases hz' : k ∈ Z
    · exact mem_insert_of_mem hz'
    · have he : k ∈ T \ Z := mem_sdiff.mpr ⟨hk,hz'⟩
      rw [ei,mem_singleton] at he
      exact mem_insert.mpr (Or.inl he)
  · intro hk
    rcases mem_insert.mp hk with rfl | hk
    · exact (mem_sdiff.mp hi).1
    · exact sub hk

/-- A trace certificate suffices for the weighted fifth-degree window
inequality. The algorithm for checking the certificate is separate. -/
theorem fourZeros_of_traceCertificate (C : Finset (Finset V))
    (bot : ∅ ∈ C) (closed : InterClosed C) (Z : Finset V) (hz : Z.card = 4)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i) (zz : ∀ i ∈ Z, x i = 0)
    (certificate : TraceCertificate Z) :
    ∃ k : V, 0 ≤ ∑ T ∈ (univ : Finset V).powersetCard 5,
      (∏ i ∈ Tᶜ, x i) * (if k ∈ T then balance C k T else 0) := by
  classical
  let A := zeroTrace C Z
  let B := oneOutsideTrace C Z
  have good (k : V) (h : ∀ i ∉ Z, k ∈ insert i Z → 0 ≤ balance C k (insert i Z)) :
      0 ≤ ∑ T ∈ (univ : Finset V).powersetCard 5,
        (∏ i ∈ Tᶜ, x i) * (if k ∈ T then balance C k T else 0) := by
    apply sum_nonneg
    intro T hT
    by_cases hn : (∏ i ∈ Tᶜ, x i) = 0
    · simp [hn]
    obtain ⟨i,hi,rfl⟩ := fourZeros_window x Z T hz (mem_powersetCard.mp hT).2 zz hn
    apply mul_nonneg (prod_nonneg fun j _ => nx j)
    split
    · exact h i hi ‹_›
    · exact le_rfl
  by_cases small : ∃ i ∉ Z, (B i).card ≤ A.card
  · obtain ⟨k,kz,hk⟩ := small
    refine ⟨k,good k ?_⟩
    intro i hi ki
    have e := (mem_insert.mp ki).resolve_right kz
    subst i
    rw [fourZeroTrace_outside C Z k kz,sub_nonneg]
    exact_mod_cast hk
  · let R := ((univ : Finset V) \ Z).image B
    have larger (i : V) (hi : i ∉ Z) : A.card < (B i).card := by
      by_contra! le
      exact small ⟨i,hi,le⟩
    have hA : A ⊆ Z.powerset := filter_subset _ _
    have hbot : ∅ ∈ A := mem_zeroTrace.mpr ⟨empty_subset _,bot⟩
    have hB : ∀ D ∈ R, D ⊆ Z.powerset ∧ InterClosed D ∧ A.card < D.card ∧
        TraceCompatible A A D := by
      intro D hD
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hD
      have niz := (mem_sdiff.mp hi).2
      exact ⟨filter_subset _ _,oneOutsideTrace_closed C Z closed i,
        larger i niz,zero_one_trace_compatible C Z closed i niz⟩
    have pairs : ∀ D ∈ R, ∀ E ∈ R, D ≠ E → TraceCompatible A D E := by
      intro D hD E hE hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hD
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hE
      exact distinct_one_trace_compatible C Z closed i j
        (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 (fun e => hne (congrArg B e))
    obtain ⟨k,kz,ks⟩ := certificate A R hA hbot (zeroTrace_closed C Z closed) hB pairs
    refine ⟨k,good k ?_⟩
    intro i hi _
    rw [fourZeroTrace_balance C Z i k hi (fun e => hi (e ▸ kz))]
    exact ks (B i) (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,rfl⟩)

/-- Reduction of the original coefficient inequality with four zero
weights to the combinatorial four-coordinate trace certificate. -/
theorem phan_fifth_of_fourZeroCertificate
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (Z : Finset V) (hz : Z.card = 4) (zz : ∀ i ∈ Z, x i = 0)
    (certificate : TraceCertificate Z) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  apply phan_of_coefficients F m x
  have bot : ∅ ∈ F.image compl := mem_image.mpr ⟨univ,top,compl_univ⟩
  have closed : InterClosed (F.image compl) := by
    intro S hS T hT
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨A ∪ B,cl A hA B hB,compl_union A B⟩
  let W := (univ : Finset V).powersetCard m
  have eq : W.image compl = (univ : Finset V).powersetCard 5 := by
    ext T
    constructor
    · intro ht
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ht
      apply mem_powersetCard.mpr
      refine ⟨subset_univ _,?_⟩
      rw [card_compl,(mem_powersetCard.mp hB).2]
      omega
    · intro ht
      refine mem_image.mpr ⟨Tᶜ,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,compl_compl _⟩
      rw [card_compl,(mem_powersetCard.mp ht).2]
      omega
  obtain ⟨k,hk⟩ := fourZeros_of_traceCertificate (F.image compl) bot closed
    Z hz x nx zz certificate
  rw [← eq,Finset.sum_image (fun _ _ _ _ e => compl_injective e)] at hk
  refine ⟨k,sub_nonneg.mp ?_⟩
  rw [← sum_sub_distrib]
  convert hk using 1
  apply sum_congr rfl
  intro B _
  rw [← mul_sub,compl_compl]
  by_cases b : k ∈ B
  · have a0 : absent F k B = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha =>
      (mem_filter.mp ha).2.2 ((mem_filter.mp ha).2.1 b)
    have p0 : present F k B = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha =>
      (mem_filter.mp ha).2.2.2 b
    simp [a0,p0,b]
  · simp [b,balance,count_present F k B b,count_absent]

end Weights
#print axioms fourZeroTrace_outside
#print axioms fourZeroTrace_balance
#print axioms distinct_one_trace_compatible
#print axioms oneOutsideTrace_ne
#print axioms fourZeros_window
#print axioms fourZeros_of_traceCertificate
#print axioms phan_fifth_of_fourZeroCertificate
end UnionClosedBoundary
