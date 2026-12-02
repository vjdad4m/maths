import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! AutoGraphForge normalized 590: the harmonic index need not bound the
minimum maximal matching number even in a connected graph of independence
number two. The examples below are clique blow-ups of the three-vertex path. -/
namespace ClawMatchHarmonic
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*) := Finset (Finset V)
def Matching (M : Family V) : Prop := ∀ p∈M, ∀ q∈M, p≠q → Disjoint p q
def Hits (F E : Family V) : Prop := ∀ e∈E, ∃ p∈F, ¬Disjoint e p
/-- A matching is inclusion-maximal iff no edge can be added disjointly. -/
def MaxMatching (E M : Family V) : Prop := M⊆E ∧ Matching M ∧ Hits M E

private theorem extend (E B : Family V) (hne : ∀ e∈E, e.Nonempty) (hB : B⊆E) (hm : Matching B) :
    ∃ M : Family V, B⊆M ∧ MaxMatching E M := by
  classical
  let L := E.powerset.filter fun M => B⊆M ∧ Matching M
  have hb : B∈L := mem_filter.mpr ⟨mem_powerset.mpr hB,Subset.rfl,hm⟩
  obtain ⟨M,hM,hmax⟩ := exists_max_image L Finset.card ⟨B,hb⟩
  obtain ⟨hME,hBM,hmatch⟩ := mem_filter.mp hM
  have hsub := mem_powerset.mp hME
  refine ⟨M,hBM,hsub,hmatch,?_⟩
  intro e he
  by_contra! h
  have hn : e∉M := by
    intro heM
    obtain ⟨x,hx⟩ := hne _ he
    exact Finset.disjoint_left.mp (h e heM) hx hx
  have him : Matching (insert e M) := by
    intro p hp q hq hne
    by_cases hpe : p=e
    · subst p
      have hqM := (mem_insert.mp hq).resolve_left (Ne.symm hne)
      exact h _ hqM
    · have hpM := (mem_insert.mp hp).resolve_left hpe
      by_cases hqe : q=e
      · subst q; exact (h _ hpM).symm
      · exact hmatch _ hpM _ ((mem_insert.mp hq).resolve_left hqe) hne
  have hcard := hmax (insert e M) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hsub),
    hBM.trans (subset_insert _ _),him⟩)
  rw [card_insert_of_notMem hn] at hcard
  omega


variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
def edges : Family V := G.edgeFinset.image Sym2.toFinset
private theorem edge_iff (e : Finset V) : e∈edges G ↔ ∃ x y, G.Adj x y ∧ e={x,y} := by
  constructor
  · intro he; obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,G.mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,ha,rfl⟩
    exact mem_image.mpr ⟨s(x,y),G.mem_edgeFinset.mpr ha,Sym2.toFinset_mk_eq⟩
private theorem pair_card {e : Finset V} (he : e∈edges G) : e.card=2 := by
  obtain ⟨x,y,h,rfl⟩ := (edge_iff G _).mp he
  simp [h.ne]

noncomputable def saturation := sInf {n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n}
/-- Summing over ordered adjacent pairs with half the undirected weight. -/
def harmonic := ∑ x : V, ∑ y : V, if G.Adj x y then 1/((G.degree x : ℚ)+G.degree y) else 0

def AlphaTwo {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ a b c, a≠b → a≠c → b≠c → H.Adj a b ∨ H.Adj a c ∨ H.Adj b c
def ClawFree {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ x a b c, H.Adj x a → H.Adj x b → H.Adj x c → a≠b → a≠c → b≠c →
    H.Adj a b ∨ H.Adj a c ∨ H.Adj b c

theorem saturation_tight (h : AlphaTwo G) :
    2*saturation G ≤ Fintype.card V ∧ Fintype.card V ≤ 2*saturation G+2 := by
  classical
  have hn (e : Finset V) (he : e∈edges G) : e.Nonempty := card_pos.mp (by rw [pair_card G he]; decide)
  obtain ⟨M,_,hm⟩ := extend (edges G) ∅ hn (empty_subset _) (by simp [Matching])
  obtain ⟨N,hN,hw⟩ := Nat.sInf_mem (s:={n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n})
    ⟨_,M,hm,rfl⟩
  let used := N.biUnion id
  let free := univ \ used
  have hu : used.card = 2*N.card := by
    have d : (N : Set (Finset V)).PairwiseDisjoint id := fun _ ha _ hb hab => hN.2.1 _ ha _ hb hab
    rw [show used.card = ∑ e∈N, e.card from card_biUnion d]
    rw [sum_congr rfl fun e he => pair_card G (hN.1 he)]
    simp [Nat.mul_comm]
  have noedge {x y : V} (hx : x∈free) (hy : y∈free) (he : G.Adj x y) : False := by
    have hmxy : {x,y}∈edges G := (edge_iff G _).mpr ⟨x,y,he,rfl⟩
    obtain ⟨p,hp,ht⟩ := hN.2.2 _ hmxy
    obtain ⟨v,hv,hp'⟩ := not_disjoint_iff.mp ht
    have hused : v∈used := mem_biUnion.mpr ⟨p,hp,hp'⟩
    rcases (by simpa using hv : v=x ∨ v=y) with rfl|rfl
    · exact (mem_sdiff.mp hx).2 hused
    · exact (mem_sdiff.mp hy).2 hused
  have hf : free.card≤2 := by
    by_contra! h3
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h3
    rcases h a b c hab hac hbc with ab|ac|bc
    · exact noedge ha hb ab
    · exact noedge ha hc ac
    · exact noedge hb hc bc
  change N.card = saturation G at hw
  have eq := card_sdiff_add_card_eq_card (subset_univ used)
  change free.card+used.card = univ.card at eq
  rw [card_univ] at eq
  omega

abbrev q (t : ℕ) := 2*t+1
abbrev Vert (t : ℕ) := Fin 3 × Fin (q t)
def blow (t : ℕ) : SimpleGraph (Vert t) where
  Adj x y := x≠y ∧ (x.1=y.1 ∨ x.1=0 ∨ y.1=0)
  symm := ⟨by grind⟩
  loopless := ⟨by simp⟩
instance {t : ℕ} : DecidableRel (blow t).Adj := fun x y =>
  inferInstanceAs (Decidable (x≠y ∧ (x.1=y.1 ∨ x.1=0 ∨ y.1=0)))

theorem alpha_two (t : ℕ) : AlphaTwo (blow t) := by
  intro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ hab hac hbc
  change (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
theorem clawfree (t : ℕ) : ClawFree (blow t) :=
  fun _ a b c _ _ _ => alpha_two t a b c
theorem connected (t : ℕ) : (blow t).Connected := by
  let x : Vert t := (0,0)
  apply ((blow t).connected_iff_exists_forall_reachable).mpr
  refine ⟨x,?_⟩; intro y
  by_cases h : x=y
  · subst y; exact Reachable.refl _
  · exact SimpleGraph.Adj.reachable (show (blow t).Adj x y from ⟨h,Or.inr (Or.inl rfl)⟩)
theorem sat_exact (t : ℕ) : saturation (blow t)=3*t+1 := by
  have h := saturation_tight (blow t) (alpha_two t)
  simp only [Fintype.card_prod,Fintype.card_fin,q] at h
  omega
def compatible (i j : Fin 3) : Bool := decide (i=j ∨ i=0 ∨ j=0)
private theorem row (t : ℕ) (x : Vert t) (w : Fin 3 → ℚ) :
    (∑ y : Vert t, if (blow t).Adj x y then w y.1 else 0) + w x.1 =
    ∑ j : Fin 3, if compatible x.1 j then (q t : ℚ)*w j else 0 := by
  calc _ = (∑ y : Vert t, if (blow t).Adj x y then w y.1 else 0) +
              ∑ y : Vert t, if y=x then w x.1 else 0 := by simp
       _ = ∑ y : Vert t, if compatible x.1 y.1 then w y.1 else 0 := by
         rw [← sum_add_distrib]
         apply sum_congr rfl; intro y _
         by_cases h : x=y
         · subst y; simp [blow,compatible]
         · by_cases hc : x.1=y.1 ∨ x.1=0 ∨ y.1=0 <;> simp [blow,compatible,h,Ne.symm h,hc]
       _ = _ := by
         rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro j _
         by_cases h : compatible x.1 j <;> simp [h]

private def d (t : ℕ) (i : Fin 3) : ℚ := if i=0 then 6*(t:ℚ)+2 else 4*t+1
theorem degree_formula (t : ℕ) (x : Vert t) : ((blow t).degree x : ℚ) = d t x.1 := by
  have n : ((blow t).degree x : ℚ) = ∑ y : Vert t, if (blow t).Adj x y then (1:ℚ) else 0 := by
    change (((blow t).neighborFinset x).card:ℚ)=_
    have he : (blow t).neighborFinset x = univ.filter (fun y => (blow t).Adj x y) := by
      ext y; simp [mem_neighborFinset]
    rw [he]; simp
  have h := row t x (fun _ => 1)
  rw [n]
  rcases x with ⟨i,a⟩
  fin_cases i <;> simp [compatible,d,Fin.sum_univ_three,q] at h ⊢ <;> linarith

theorem harmonic_formula (t : ℕ) : harmonic (blow t) =
    (q t : ℚ)*( (2*t : ℚ)/(2*(6*t+2)) + (4*t : ℚ)/(2*(4*t+1)) +
                   4*(q t : ℚ)/(10*t+3)) := by
  let W (i : Fin 3) (j : Fin 3) := 1/(d t i+d t j)
  let A (i : Fin 3) := (∑ j : Fin 3, if compatible i j then (q t : ℚ)*W i j else 0)-W i i
  have R (x : Vert t) : (∑ y : Vert t, if (blow t).Adj x y then
      1/(((blow t).degree x : ℚ)+(blow t).degree y) else 0) = A x.1 := by
    simp_rw [degree_formula]
    exact eq_sub_of_add_eq (row t x (W x.1))
  rw [harmonic,sum_congr rfl fun x _ => R x,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  congr 1
  simp [A,W,d,compatible,Fin.sum_univ_three,q]
  ring_nf
theorem harmonic_defect (t : ℕ) :
    3*(q t : ℚ)/2-harmonic (blow t) =
      (q t : ℚ)^4 / ((6*(t:ℚ)+2)*(4*t+1)*(10*t+3)) := by
  rw [harmonic_formula]
  simp only [q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have h₁ : (6*(t:ℚ)+2)≠0 := by positivity
  have h₂ : (4*(t:ℚ)+1)≠0 := by positivity
  have h₃ : (10*(t:ℚ)+3)≠0 := by positivity
  field_simp
  ring

/-- The gap grows at least linearly with the clique size. -/
theorem linear_gap (t : ℕ) :
    (q t : ℚ)/30 - 1/2 < (saturation (blow t) : ℚ)-harmonic (blow t) := by
  have pos : 0 < (6*(t:ℚ)+2)*(4*t+1)*(10*t+3) := by positivity
  have low : (q t : ℚ)/30 < (q t : ℚ)^4 / ((6*(t:ℚ)+2)*(4*t+1)*(10*t+3)) := by
    rw [lt_div_iff₀ pos,← sub_pos]
    simp only [q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring_nf
    positivity
  rw [← harmonic_defect] at low
  rw [sat_exact]; simp only [q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at *
  linarith

theorem unbounded_gap (k : ℕ) : ∃ t, (blow t).Connected ∧ ClawFree (blow t) ∧
    harmonic (blow t)+(k : ℚ) < saturation (blow t) := by
  let t := 15*k+7
  refine ⟨t,connected t,clawfree t,?_⟩
  have h := linear_gap t
  simp only [q,t,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  linarith

theorem normalized_590_counterexample : (blow 7).Connected ∧ ClawFree (blow 7) ∧
    Fintype.card (Vert 7)=45 ∧ saturation (blow 7)=22 ∧
    harmonic (blow 7)=2045205/93148 ∧ harmonic (blow 7)<saturation (blow 7) := by
  refine ⟨connected 7,clawfree 7,by decide,by rw [sat_exact],?_,?_⟩
  · rw [harmonic_formula]; norm_num [q]
  · rw [sat_exact,harmonic_formula]; norm_num [q]

#print axioms sat_exact
#print axioms harmonic_defect
#print axioms unbounded_gap
#print axioms normalized_590_counterexample
end ClawMatchHarmonic
