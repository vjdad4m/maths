import CardinalityPointTraceDecomposition
import CardinalityUntiedFramedJoin

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem trace_subset_anchor {F : Finset (Finset V)} {T R P : Finset V}
    (p : P∈pointTraceFamily F T R) : P⊆T := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp p
  exact inter_subset_right

theorem trace_block_intersection_exists
    (H : Finset (Finset V)) (T : Finset V) (tH : T∈H)
    (ints : ∀ P∈H,∀ Q∈H,P∩Q∈H) (K : Finset (Finset V)) (sub : K⊆H) :
    ∃ D∈H, ∀ y : V, y∈D ↔ y∈T ∧ ∀ P∈K,y∈P := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨T,tH,fun y => by simp⟩
  | insert P K pn ih =>
    have p : P∈H := sub (mem_insert_self _ _)
    have ks : K⊆H := fun _ h => sub (mem_insert_of_mem h)
    obtain ⟨D,d,desc⟩ := ih ks
    refine ⟨P∩D,ints P p D d,?_⟩
    intro y
    rw [mem_inter,desc]
    constructor
    · rintro ⟨yp,yt,all⟩
      refine ⟨yt,?_⟩
      intro Q q
      rcases mem_insert.mp q with rfl|q
      · exact yp
      · exact all Q q
    · rintro ⟨yt,all⟩
      exact ⟨all P (mem_insert_self _ _),yt,fun Q q => all Q (mem_insert_of_mem q)⟩

/-- A fixed completion block that has the same intersection with every
member missing the chosen point gives an injective completion. -/
theorem trace_stable_block_double_balance
    (H : Finset (Finset V)) (x : V) (D : Finset V) (xd : x∈D) (dH : D∈H)
    (un : ∀ P∈H,∀ Q∈H,P∪Q∈H)
    (stable : ∀ P∈H,∀ Q∈H,x∉P → x∉Q → ∀ y∈D, y∈P ↔ y∈Q) :
    0≤score H x ∧ 0≤ordinaryBalance H x := by
  classical
  have inj (P Q : Finset V) (p : P∈H) (q : Q∈H) (xp : x∉P) (xq : x∉Q)
      (h : P∪D=Q∪D) : P=Q := by
    ext y
    by_cases yd : y∈D
    · exact stable P p Q q xp xq y yd
    · have yh : y∈P∪D ↔ y∈Q∪D := by rw [h]
      simpa [yd] using yh
  constructor
  · apply score_nonnegative_of_monotone_completion H x (fun P => P∪D)
    · intro P p _
      exact ⟨un P p D dH,mem_union_right _ xd⟩
    · intro P _ _
      exact subset_union_left
    · intro P p Q q xp xq h
      exact inj P Q p q xp xq h
  · let N := H.filter (fun P => x∉P)
    let Y := H.filter (fun P => x∈P)
    have fits : ∀ P∈N, P∪D∈Y := by
      intro P p
      exact mem_filter.mpr ⟨un P (mem_filter.mp p).1 D dH,mem_union_right _ xd⟩
    have one : Set.InjOn (fun P : Finset V => P∪D) (↑N : Set (Finset V)) := by
      intro P p Q q eq
      obtain ⟨pF,xp⟩ := mem_filter.mp p
      obtain ⟨qF,xq⟩ := mem_filter.mp q
      exact inj P Q pF qF xp xq eq
    have c : N.card≤Y.card := card_le_card_of_injOn _ fits one
    have w : ordinaryBalance H x = (Y.card:ℤ)-(N.card:ℤ) := by
      unfold ordinaryBalance
      rw [←sum_filter_add_sum_filter_not H (fun P => x∈P) (fun A => if x∈A then (1:ℤ) else -1)]
      have yes : (∑ A∈Y,if x∈A then (1:ℤ) else -1)=(Y.card:ℤ) := by
        calc
          _ = ∑ A∈Y,(1:ℤ) := sum_congr rfl (fun A ha => if_pos (mem_filter.mp ha).2)
          _ = _ := by simp
      have no : (∑ A∈N,if x∈A then (1:ℤ) else -1)=-(N.card:ℤ) := by
        calc
          _ = ∑ A∈N,(-1:ℤ) := sum_congr rfl (fun A ha => if_neg (mem_filter.mp ha).2)
          _ = _ := by simp
      change (∑ A∈Y,_) + (∑ A∈N,_) = _
      rw [yes,no]
      ring
    rw [w]
    exact sub_nonneg.mpr (by exact_mod_cast c)

/-- A finite Boolean trace family supports a weighted and ordinary
balance at every point, not just at a fiber-specific witness. -/
theorem boolean_trace_double_balance
    (H : Finset (Finset V)) (T : Finset V) (x : V) (xT : x∈T)
    (top : T∈H) (sub : ∀ P∈H,P⊆T)
    (un : ∀ P∈H,∀ Q∈H,P∪Q∈H)
    (comp : ∀ P∈H,T\P∈H) :
    0≤score H x ∧ 0≤ordinaryBalance H x := by
  classical
  have ints : ∀ P∈H,∀ Q∈H,P∩Q∈H := by
    intro P hp Q hq
    have cla := comp _ (un _ (comp _ hp) _ (comp _ hq))
    have eq : T\((T\P)∪(T\Q))=P∩Q := by
      ext y
      have yp := sub P hp (x:=y)
      have yq := sub Q hq (x:=y)
      simp only [mem_sdiff,mem_union,mem_inter]
      tauto
    rwa [eq] at cla
  let K := H.filter (fun P => x∈P)
  obtain ⟨D,dH,desc⟩ := trace_block_intersection_exists H T top ints K (filter_subset _ _)
  have xd : x∈D := (desc x).mpr ⟨xT,fun P p => (mem_filter.mp p).2⟩
  have dis (P : Finset V) (p : P∈H) (xp : x∉P) : Disjoint P D := by
    apply disjoint_left.mpr
    intro y yp yd
    have xc : x∈T\P := mem_sdiff.mpr ⟨xT,xp⟩
    have hc : T\P∈K := mem_filter.mpr ⟨comp P p,xc⟩
    exact (mem_sdiff.mp ((desc y).mp yd |>.2 _ hc)).2 yp
  refine trace_stable_block_double_balance H x D xd dH un ?_
  intro P p Q q xp xq y yd
  exact iff_of_false (fun yp => disjoint_left.mp (dis P p xp) yp yd)
    (fun yq => disjoint_left.mp (dis Q q xq) yq yd)

/-- If all occupied anchor-trace fibers are closed under relative
complement, every point of the anchor is a global weighted witness.
The Boolean atoms may vary from one exterior to another. -/
theorem cardinalityWeighted_boolean_trace_fibers
    (F : Finset (Finset V)) (T : Finset V) (tF : T∈F)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (comp : ∀ R∈F.image (fun A => A\T),∀ P∈pointTraceFamily F T R,
      T\P∈pointTraceFamily F T R) :
    ∀ x∈T,0≤score F x := by
  intro x xT
  apply score_nonnegative_from_pointTrace_fibers F T x xT
  intro R r
  exact boolean_trace_double_balance (pointTraceFamily F T R) T x xT
    (anchor_mem_pointTraceFamily F T R tF cl r) (fun _ => trace_subset_anchor)
    (pointTraceFamily_closed F T R cl) (comp R r)

#print axioms trace_stable_block_double_balance
#print axioms boolean_trace_double_balance
#print axioms cardinalityWeighted_boolean_trace_fibers
end UnionClosedBoundary
