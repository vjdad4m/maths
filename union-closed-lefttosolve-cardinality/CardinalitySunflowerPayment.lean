import CardinalityThreeGateFiberObstructions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Every input is charged once for each missing petal. Any output
receives at most one charge per petal it contains. -/
theorem sunflower_extension_payment
    (J U : Finset (Finset V)) (G : Finset V) (r : ℕ)
    (jG : ∀ A∈J,A⊆G)
    (extend : ∀ A∈J,∀ x∈G,x∉A→insert x A∈U) :
    (∑ A∈J,2*((G.card:ℤ)-(A.card:ℤ))*((r:ℤ)+(A.card:ℤ)+1)) ≤
      ∑ B∈U,2*(B.card:ℤ)*((r:ℤ)+(B.card:ℤ)) := by
  classical
  let D := J.sigma (fun A => G\A)
  let jump (e : Σ _ : Finset V,V) := insert e.2 e.1
  let cost (e : Σ _ : Finset V,V) : ℤ := 2*((r:ℤ)+(e.1.card:ℤ)+1)
  have pay : (∑ e∈D,cost e) =
      ∑ A∈J,2*((G.card:ℤ)-(A.card:ℤ))*((r:ℤ)+(A.card:ℤ)+1) := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro A a
    change (∑ _∈G\A,(2*((r:ℤ)+(A.card:ℤ)+1)))=_
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (jG A a),Nat.cast_sub (card_le_card (jG A a))]
    ring
  have hits (e : Σ _ : Finset V,V) (h : e∈D) : jump e∈U := by
    obtain ⟨j,g⟩ := mem_sigma.mp h
    obtain ⟨xG,xA⟩ := mem_sdiff.mp g
    exact extend _ j _ xG xA
  rw [←pay,←sum_fiberwise_of_maps_to hits cost]
  apply sum_le_sum
  intro B _
  let M := D.filter (fun e => jump e=B)
  have act (e : Σ _ : Finset V,V) (h : e∈M) :
      e.2∉e.1 ∧ insert e.2 e.1=B := by
    obtain ⟨d,b⟩ := mem_filter.mp h
    exact ⟨(mem_sdiff.mp (mem_sigma.mp d).2).2,b⟩
  have toB : ∀ e∈M,e.2∈B := by
    intro e h
    exact (act e h).2 ▸ mem_insert_self _ _
  have inj : Set.InjOn (fun e : Σ _ : Finset V,V => e.2) (↑M : Set (Σ _ : Finset V,V)) := by
    rintro ⟨A,x⟩ a ⟨C,y⟩ c xy
    change x=y at xy
    subst y
    obtain ⟨na,ea⟩ := act ⟨A,x⟩ a
    obtain ⟨nc,ec⟩ := act ⟨C,x⟩ c
    have e := congrArg (fun P : Finset V => P.erase x) (ea.trans ec.symm)
    have equ : A=C := by simpa [na,nc] using e
    subst C
    rfl
  have cnt : M.card≤B.card := card_le_card_of_injOn _ toB inj
  have e : (∑ a∈M,cost a)=(M.card:ℤ)*(2*((r:ℤ)+(B.card:ℤ))) := by
    calc
      _ = ∑ _∈M,2*((r:ℤ)+(B.card:ℤ)) := by
        apply sum_congr rfl
        intro a ah
        obtain ⟨n,m⟩ := act a ah
        have h := congrArg card m
        rw [card_insert_of_notMem n] at h
        unfold cost
        omega
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  change (∑ a∈M,cost a)≤_
  rw [e]
  have z := Int.mul_le_mul_of_nonneg_right (show (M.card:ℤ)≤(B.card:ℤ) by omega)
    (show 0≤2*((r:ℤ)+(B.card:ℤ)) by omega)
  simpa [mul_assoc,mul_left_comm,mul_comm] using z

theorem sunflower_same_trace_payment (J U : Finset (Finset V))
    (same : ∀ A∈J,A.Nonempty→A∈U) :
    (∑ A∈J,(A.card:ℤ))≤∑ B∈U,(B.card:ℤ) := by
  classical
  have sub : J.erase ∅⊆U := by
    intro A a
    obtain ⟨ne,j⟩ := mem_erase.mp a
    exact same A j (nonempty_iff_ne_empty.mpr ne)
  have q := sum_le_sum_of_subset_of_nonneg sub (fun A _ _ => Int.natCast_nonneg A.card)
  by_cases zero : (∅:Finset V)∈J
  · rw [←sum_erase_add J (fun A => (A.card:ℤ)) zero,card_empty,Nat.cast_zero,add_zero]
    exact q
  · rwa [erase_eq_of_notMem zero] at q

/-- An upward family on the petal set has nonnegative ordinary
aggregate, because addition of each missing petal is injective. -/
theorem sunflower_upset_ordinary (U : Finset (Finset V)) (G : Finset V)
    (uG : ∀ B∈U,B⊆G) (up : ∀ B∈U,∀ x∈G,insert x B∈U) :
    0≤∑ B∈U, (2*(B.card:ℤ)-(G.card:ℤ)) := by
  classical
  have point (x : V) (xG : x∈G) : 0≤ordinaryBalance U x := by
    let N := U.filter (fun C => x∉C)
    let Y := U.filter (fun C => x∈C)
    have maps : ∀ C∈N,insert x C∈Y := fun C c =>
      mem_filter.mpr ⟨up C (mem_filter.mp c).1 x xG,mem_insert_self _ _⟩
    have inj : Set.InjOn (insert x) (↑N : Set (Finset V)) := by
      intro A a B b e
      have h := congrArg (fun C : Finset V => C.erase x) e
      simpa [(mem_filter.mp a).2,(mem_filter.mp b).2] using h
    have cnt : N.card≤Y.card := card_le_card_of_injOn (insert x) maps inj
    unfold ordinaryBalance
    rw [←sum_filter_add_sum_filter_not U (fun A => x∈A) (fun A => if x∈A then (1:ℤ) else -1)]
    have pos : (∑ A∈Y,if x∈A then (1:ℤ) else -1)=(Y.card:ℤ) := by
      calc
        _ = ∑ _∈Y,(1:ℤ) := sum_congr rfl (fun A a => if_pos (mem_filter.mp a).2)
        _ = _ := by simp
    have neg : (∑ A∈N,if x∈A then (1:ℤ) else -1)=-(N.card:ℤ) := by
      calc
        _ = ∑ _∈N,(-1:ℤ) := sum_congr rfl (fun A a => if_neg (mem_filter.mp a).2)
        _ = _ := by simp
    change 0≤(∑ A∈Y,_) + (∑ A∈N,_)
    rw [pos,neg]
    omega
  have total : 0≤∑ x∈G,ordinaryBalance U x := sum_nonneg (fun x xG => point x xG)
  unfold ordinaryBalance at total
  rw [sum_comm] at total
  simp only [sum_signed_hits] at total
  have e : (∑ B∈U,gateImbalance G B) =
      ∑ B∈U,(2*(B.card:ℤ)-(G.card:ℤ)) := by
    apply sum_congr rfl
    intro B b
    rw [gateImbalance,inter_eq_left.mpr (uG B b)]
  exact e ▸ total

/-- All charges on an arbitrary number of petal inputs are paid by
the core-present upset. Weight the chosen core point by the number
of petals and each petal by one. -/
theorem sunflower_abstract_fiber_budget
    (J U : Finset (Finset V)) (G : Finset V) (r h : ℕ) (hpos : 1≤h)
    (jG : ∀ A∈J,A⊆G) (uG : ∀ A∈U,A⊆G)
    (add : ∀ A∈J,∀ x∈G,x∉A→insert x A∈U)
    (same : ∀ A∈J,A.Nonempty→A∈U)
    (up : ∀ B∈U,∀ x∈G,insert x B∈U) :
    (∑ A∈J,(2*((G.card:ℤ)-(A.card:ℤ))*((r:ℤ)+(A.card:ℤ)+1)+(A.card:ℤ))) ≤
      ∑ B∈U, (2*(B.card:ℤ)*((r:ℤ)+(h:ℤ)+(B.card:ℤ))-((G.card:ℤ)-(B.card:ℤ))) := by
  have w := sunflower_extension_payment J U G r jG add
  have self := sunflower_same_trace_payment J U same
  have upO := sunflower_upset_ordinary U G uG up
  rw [sum_add_distrib]
  have pay : (∑ B∈U,2*(B.card:ℤ)*((r:ℤ)+(B.card:ℤ)))+(∑ B∈U,(B.card:ℤ)) ≤
      ∑ B∈U, (2*(B.card:ℤ)*((r:ℤ)+(h:ℤ)+(B.card:ℤ))-((G.card:ℤ)-(B.card:ℤ))) := by
    calc
      _ ≤ ((∑ B∈U,2*(B.card:ℤ)*((r:ℤ)+(B.card:ℤ)))+(∑ B∈U,(B.card:ℤ))) +
        (∑ B∈U, (2*(B.card:ℤ)-(G.card:ℤ))) := by omega
      _ = ∑ B∈U, (2*(B.card:ℤ)*((r:ℤ)+(B.card:ℤ)) + (B.card:ℤ) +
            (2*(B.card:ℤ)-(G.card:ℤ))) := by
        rw [sum_add_distrib,sum_add_distrib]
      _ ≤ _ := by
        apply sum_le_sum
        intro B _
        have hh := Int.mul_nonneg (show 0≤2*(B.card:ℤ) by omega)
          (show 0≤(h:ℤ)-1 by omega)
        ring_nf at hh ⊢
        omega
  exact (add_le_add w self).trans pay

#print axioms sunflower_extension_payment
#print axioms sunflower_same_trace_payment
#print axioms sunflower_upset_ordinary
#print axioms sunflower_abstract_fiber_budget
end UnionClosedBoundary
