import CubicMinimumOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Incidence counting for independent sets and endpoints of a maximal matching. -/
namespace CubicMatchingIndependence
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

def cross (A B : Finset V) : ℕ := ∑ a∈A, (B.filter fun b=>G.Adj a b).card

theorem cross_symm (A B : Finset V) : cross G A B = cross G B A := by
  unfold cross
  simp_rw [card_filter]
  rw [sum_comm]
  congr 1
  ext b
  congr 1
  ext a
  by_cases h : G.Adj a b
  · simp [h,h.symm]
  · have nh : ¬G.Adj b a := fun r=>h r.symm
    simp [h,nh]

theorem cross_compl_degree (cub : ∀ x,G.degree x=3) (A : Finset V)
    (ind : ∀ x∈A,∀ y∈A,¬G.Adj x y) : cross G A (univ \ A)=3*A.card := by
  have eq (x) (hx : x∈A) : ((univ \ A).filter fun b=>G.Adj x b)=G.neighborFinset x := by
    ext y
    simp only [mem_filter,mem_sdiff,mem_univ,true_and,mem_neighborFinset]
    exact ⟨fun h=>h.2,fun h=>⟨fun hy=>ind x hx y hy h,h⟩⟩
  unfold cross
  calc
    _ = ∑ x∈A, (3:ℕ) := sum_congr rfl (fun x hx=>by rw [eq x hx,card_neighborFinset_eq_degree,cub])
    _ = _ := by simp [Nat.mul_comm]

theorem cross_cap (cub : ∀ x,G.degree x=3) (A B : Finset V) (d : Disjoint A B)
    (internal : ∀ x∈A,∃ y∈A,G.Adj x y) : cross G A B≤2*A.card := by
  have bound (x) (hx : x∈A) : (B.filter fun b=>G.Adj x b).card≤2 := by
    obtain ⟨y,hy,hxy⟩ := internal x hx
    have sub : B.filter (fun b=>G.Adj x b)⊆(G.neighborFinset x).erase y := by
      intro z hz
      obtain ⟨hb,hxz⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨fun e=>Finset.disjoint_left.mp d (e.symm ▸ hy) hb, (G.mem_neighborFinset x z).mpr hxz⟩
    have ymem : y∈G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    have le := card_le_card sub
    rw [card_erase_of_mem ymem,card_neighborFinset_eq_degree,cub] at le
    exact le
  unfold cross
  calc
    _ ≤ ∑ x∈A,(2:ℕ) := sum_le_sum bound
    _ = _ := by simp [Nat.mul_comm]

theorem matching_order_bound (cub : ∀ x,G.degree x=3) (S : Finset V) (m : ℕ)
    (ends : S.card=2*m)
    (maximal : ∀ x∉S,∀ y∉S,¬G.Adj x y)
    (internal : ∀ x∈S,∃ y∈S,G.Adj x y) : 3*Fintype.card V≤10*m := by
  let U := (univ : Finset V) \ S
  have sub := card_sdiff_add_card_eq_card (subset_univ S)
  have ind : ∀ x∈U,∀ y∈U,¬G.Adj x y := by
    simpa only [U,mem_sdiff,mem_univ,true_and] using maximal
  have Uc : (univ : Finset V) \ U = S := by ext x; simp [U]
  have k := cross_compl_degree G cub U ind
  rw [Uc,cross_symm] at k
  have bound := cross_cap G cub S U (Finset.disjoint_left.mpr (fun _ hx hy=>(mem_sdiff.mp hy).2 hx) : Disjoint S (univ \ S)) internal
  rw [k,ends] at bound
  change U.card+S.card=univ.card at sub
  rw [ends,card_univ] at sub
  omega

theorem cubic_independent_half (cub : ∀ x,G.degree x=3) (A : Finset V)
    (ind : ∀ x∈A,∀ y∈A,¬G.Adj x y) : 2*A.card≤Fintype.card V := by
  let B := (univ : Finset V) \ A
  have sub := card_sdiff_add_card_eq_card (subset_univ A)
  have a := cross_compl_degree G cub A ind
  change cross G A B=3*A.card at a
  rw [cross_symm] at a
  have upper : cross G B A≤3*B.card := by
    unfold cross
    calc
      _ ≤ ∑ x∈B,(3:ℕ) := sum_le_sum (by
        intro x _
        have sub' : A.filter (fun y=>G.Adj x y)⊆G.neighborFinset x := by
          intro y hy
          exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
        simpa [card_neighborFinset_eq_degree,cub] using card_le_card sub')
      _ = _ := by simp [Nat.mul_comm]
  rw [a] at upper
  change B.card+A.card=univ.card at sub
  rw [card_univ] at sub
  omega

theorem exceptions (m n a : ℕ) (positive : m≥2) (even : Even n)
    (hn : 3*n≤10*m) (ha : 2*a≤n) (bad : ¬ a≤2*m-2) :
    (m=2 ∧ n=6 ∧ a=3) ∨ (m=3 ∧ n=10 ∧ a=5) := by
  obtain ⟨half,eq⟩ := even
  omega

#print axioms matching_order_bound
#print axioms cubic_independent_half
#print axioms exceptions
end CubicMatchingIndependence
