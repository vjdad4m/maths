import CardinalityHypergraphCanonicalSelections
import CardinalityGraphUniformMoments

namespace UnionClosedBoundary
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem hyper_missing_count_bound (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ 2≤(ends e).card) (x : V) (hx : x∈E) :
    4*(T.powerset.filter (fun S => x∉graphOmittedEdges E ends S)).card≤2^T.card := by
  classical
  have eq : T.powerset.filter (fun S => x∉graphOmittedEdges E ends S)=
      T.powerset.filter (ends x⊆·) := by
    ext S
    simp [graphOmittedEdges,hx]
  rw [eq,card_of_powerset_interval (ends x) T (p x hx).1]
  have z : (ends x).card≤T.card := card_le_card (p x hx).1
  calc
    _ = 2^2*2^(T.card-(ends x).card) := by norm_num
    _ ≤ 2^(ends x).card*2^(T.card-(ends x).card) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (p x hx).2)
    _ = _ := by rw [←pow_add,show (ends x).card+(T.card-(ends x).card)=T.card by omega]

private theorem hyper_missing_signed (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ 2≤(ends e).card) (x : V) (hx : x∈E) :
    (4:ℤ)*((T.powerset.filter (fun S => x∉graphOmittedEdges E ends S)).card:ℤ)≤(2:ℤ)^T.card := by
  exact_mod_cast hyper_missing_count_bound E ends T p x hx

theorem hyper_uniform_size_lower (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ 2≤(ends e).card) :
    3*(E.card:ℤ)*(2:ℤ)^T.card≤4*∑ S∈T.powerset,((graphOmittedEdges E ends S).card:ℤ) := by
  classical
  let G := graphOmittedEdges E ends
  let M := (2:ℤ)^T.card
  have c (S : Finset W) : ((G S).card:ℤ)=∑ e∈E,if e∈G S then (1:ℤ) else 0 := by
    have eq : E.filter (·∈G S)=G S := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨graph_omitted_subset E ends S h,h⟩⟩
    rw [sum_boole,eq]
  have t (e : V) (he : e∈E) :
      3*M≤4*∑ S∈T.powerset, if e∈G S then (1:ℤ) else 0 := by
    have a := card_filter_add_card_filter_not (s:=T.powerset) (p:=fun S => e∈G S)
    have a' : (((T.powerset.filter (fun S => e∈G S)).card:ℕ):ℤ)+
        (((T.powerset.filter (fun S => e∉G S)).card:ℕ):ℤ)=M := by
      have c : ((T.powerset.card:ℕ):ℤ)=M := by simp [M,card_powerset]
      rw [←c]
      exact_mod_cast a
    have m : (4:ℤ)*((T.powerset.filter (fun S => e∉G S)).card:ℤ)≤M :=
      hyper_missing_signed E ends T p e he
    rw [sum_boole]
    omega
  have h := sum_le_sum t
  rw [←mul_sum,sum_const,nsmul_eq_mul] at h
  change 3*(E.card:ℤ)*M≤4*∑ S∈T.powerset,((G S).card:ℤ)
  simp_rw [c]
  rw [sum_comm]
  simp only [←mul_sum] at h
  linarith only [h]

private theorem hyper_uniform_weighted_one (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ 2≤(ends e).card) (x : V) (hx : x∈E) :
    ((E.card:ℤ)+1)*(2:ℤ)^T.card≤4*∑ S∈T.powerset,contribution x (graphOmittedEdges E ends S) := by
  classical
  let G := graphOmittedEdges E ends
  let P : ℤ := E.card
  let M := (2:ℤ)^T.card
  let miss := T.powerset.filter (fun S => x∉G S)
  let mark (S : Finset W) : ℤ := if x∉G S then 2*((G S).card:ℤ)+1 else 0
  have eq (S : Finset W) :
      contribution x (G S)=((G S).card:ℤ)-mark S := by
    by_cases h : x∈G S
    · simp [mark,contribution,h]
    · simp [mark,contribution,h]; ring
  have cap : (∑ S∈T.powerset,mark S)≤(miss.card:ℤ)*(2*P-1) := by
    have u (S : Finset W) (s : S∈miss) : 2*((G S).card:ℤ)+1≤2*P-1 := by
      have prop := (mem_filter.mp s).2
      have sub : G S⊆E.erase x := fun y yy => mem_erase.mpr
        ⟨fun e => prop (e ▸ yy),graph_omitted_subset E ends S yy⟩
      have h := card_le_card sub
      rw [card_erase_of_mem hx] at h
      have p0 := card_pos.mpr ⟨x,hx⟩
      omega
    unfold mark
    rw [←sum_filter,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum u
  have size := hyper_uniform_size_lower E ends T p
  have m : 4*(miss.card:ℤ)≤M := hyper_missing_signed E ends T p x hx
  have ep : 0≤2*P-1 := by
    have p0 := card_pos.mpr ⟨x,hx⟩
    omega
  have b := Int.mul_le_mul_of_nonneg_right m ep
  change (P+1)*M≤4*∑ S∈T.powerset,contribution x (G S)
  simp_rw [eq]
  rw [sum_sub_distrib]
  nlinarith only [size,cap,b]

private theorem hyper_uniform_ordinary_one (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ 2≤(ends e).card) (x : V) (hx : x∈E) :
    (2:ℤ)^T.card≤2*∑ S∈T.powerset,
      if x∈graphOmittedEdges E ends S then (1:ℤ) else -1 := by
  classical
  let G := graphOmittedEdges E ends
  let q := (T.powerset.filter (fun S => x∉G S)).card
  let M := (2:ℤ)^T.card
  have eq (S : Finset W) : (if x∈G S then (1:ℤ) else -1)=
      1-(if x∉G S then 2 else 0) := by by_cases p : x∈G S <;> simp [p]
  have sum : (∑ S∈T.powerset,if x∉G S then (2:ℤ) else 0)=2*(q:ℤ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  change M≤2*∑ S∈T.powerset,if x∈G S then (1:ℤ) else -1
  simp_rw [eq]
  rw [sum_sub_distrib,sum,sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  have h : 4*(q:ℤ)≤M := hyper_missing_signed E ends T p x hx
  omega

/-- If unsupported selections occupy at most a quarter of the
Boolean cube, every label is a weighted and ordinary witness. -/
theorem hyper_every_edge_of_bad_selection_budget
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ 2≤(ends e).card)
    (budget : 4*(hyperBadSelections E ends T).card≤2^T.card) (x : V) (hx : x∈E) :
    (0≤score (graphDerivedFamily E ends T) x) ∧
      (0≤∑ A∈graphDerivedFamily E ends T,if x∈A then (1:ℤ) else -1) := by
  classical
  let B := hyperBadSelections E ends T
  let M := (2:ℤ)^T.card
  let P : ℤ := E.card
  have b : 4*(B.card:ℤ)≤M := by dsimp only [B,M]; exact_mod_cast budget
  have p0 : 0≤P := Int.natCast_nonneg _
  have M0 : 0≤M := by unfold M; positivity
  have bbq := Int.mul_le_mul_of_nonneg_right b p0
  constructor
  · have cut := hyper_sum_by_supported_selections E ends T (contribution x)
    have raw := hyper_uniform_weighted_one E ends T p x hx
    have point (S : Finset W) : contribution x (graphOmittedEdges E ends S)≤P := by
      have ct := card_le_card (graph_omitted_subset E ends S)
      unfold contribution
      split
      · omega
      · omega
    have lost : (∑ S∈B,contribution x (graphOmittedEdges E ends S))≤(B.card:ℤ)*P := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun S _ => point S)
    change (P+1)*M≤_ at raw
    unfold score
    linarith only [cut,raw,lost,bbq,M0]
  · let f (A : Finset V) : ℤ := if x∈A then 1 else -1
    have cut := hyper_sum_by_supported_selections E ends T f
    have raw : M≤2*∑ S∈T.powerset,f (graphOmittedEdges E ends S) := hyper_uniform_ordinary_one E ends T p x hx
    have lost : (∑ S∈B,f (graphOmittedEdges E ends S))≤B.card := by
      rw [←mul_one (B.card:ℤ),←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun S _ => by unfold f; split <;> omega)
    change 0≤∑ A∈graphDerivedFamily E ends T,f A
    change (∑ A∈graphDerivedFamily E ends T,f A)+(∑ S∈B,f (graphOmittedEdges E ends S))=
      ∑ S∈T.powerset,f (graphOmittedEdges E ends S) at cut
    omega

#print axioms hyper_every_edge_of_bad_selection_budget
end UnionClosedBoundary
