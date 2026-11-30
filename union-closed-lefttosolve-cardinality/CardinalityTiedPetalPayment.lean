import CardinalitySunflowerPayment

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem remove_appended_block (A B : Finset V) (h : Disjoint A B) :
    (A∪B)\B=A := by
  ext x
  simp only [mem_sdiff,mem_union]
  exact ⟨fun ⟨w,n⟩ => w.resolve_right n,fun a => ⟨Or.inl a,disjoint_left.mp h a⟩⟩

/-- Charge each missing point to the set obtained by adding its whole
block. A fixed receiving set and a fixed point recover at most one
source, even when different blocks have different cardinalities. -/
theorem sunflower_tied_extension_payment
    (J U : Finset (Finset V)) (G : Finset V) (P : V→Finset V) (r : ℕ)
    (jG : ∀ A∈J,A⊆G) (covered : ∀ x∈G,x∈P x)
    (separated : ∀ A∈J,∀ x∈G,x∉A→Disjoint A (P x))
    (extend : ∀ A∈J,∀ x∈G,x∉A→A∪P x∈U) :
    (∑ A∈J,2*((G.card:ℤ)-(A.card:ℤ))*((r:ℤ)+(A.card:ℤ)+1)) ≤
      ∑ B∈U,2*(B.card:ℤ)*((r:ℤ)+(B.card:ℤ)) := by
  classical
  let D := J.sigma (fun A => G\A)
  let jump (e : Σ _ : Finset V,V) := e.1∪P e.2
  let cost (e : Σ _ : Finset V,V) : ℤ := 2*((r:ℤ)+(e.1.card:ℤ)+1)
  have pay : (∑ e∈D,cost e) =
      ∑ A∈J,2*((G.card:ℤ)-(A.card:ℤ))*((r:ℤ)+(A.card:ℤ)+1) := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro A a
    change (∑ _∈G\A,(2*((r:ℤ)+(A.card:ℤ)+1)))=_
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (jG A a),Nat.cast_sub (card_le_card (jG A a))]
    ring
  have pull (e : Σ _ : Finset V,V) (h : e∈D) : e.1∈J ∧ e.2∈G ∧ e.2∉e.1 := by
    obtain ⟨j,g⟩ := mem_sigma.mp h
    exact ⟨j,(mem_sdiff.mp g).1,(mem_sdiff.mp g).2⟩
  have hits (e : Σ _ : Finset V,V) (h : e∈D) : jump e∈U := by
    obtain ⟨j,xg,xa⟩ := pull e h
    exact extend _ j _ xg xa
  rw [←pay,←sum_fiberwise_of_maps_to hits cost]
  apply sum_le_sum
  intro B _
  let M := D.filter (fun e => jump e=B)
  have act (e : Σ _ : Finset V,V) (h : e∈M) :
      e.2∈P e.2 ∧ Disjoint e.1 (P e.2) ∧ e.1∪P e.2=B := by
    obtain ⟨d,b⟩ := mem_filter.mp h
    obtain ⟨j,xg,xa⟩ := pull e d
    exact ⟨covered _ xg,separated _ j _ xg xa,b⟩
  have toB : ∀ e∈M,e.2∈B := by
    intro e h
    obtain ⟨x,_,eq⟩ := act e h
    exact eq ▸ mem_union_right _ x
  have inj : Set.InjOn (fun e : Σ _ : Finset V,V => e.2) (↑M : Set (Σ _ : Finset V,V)) := by
    rintro ⟨A,x⟩ a ⟨C,y⟩ c xy
    change x=y at xy
    subst y
    obtain ⟨_,na,ea⟩ := act ⟨A,x⟩ a
    obtain ⟨_,nc,ec⟩ := act ⟨C,x⟩ c
    apply Sigma.ext (α := Finset V)
    · exact (remove_appended_block A (P x) na).symm.trans
        ((congrArg (fun T : Finset V => T\P x) (ea.trans ec.symm)).trans (remove_appended_block C (P x) nc))
    · rfl
  have cnt : M.card≤B.card := card_le_card_of_injOn _ toB inj
  have left : (∑ a∈M,cost a)≤(M.card:ℤ)*(2*((r:ℤ)+(B.card:ℤ))) := by
    calc
      _ ≤ ∑ _∈M,2*((r:ℤ)+(B.card:ℤ)) := by
        apply sum_le_sum
        intro a ah
        obtain ⟨inc,sep,eq⟩ := act a ah
        have h := congrArg card eq
        rw [card_union_of_disjoint sep] at h
        have hn := card_pos.mpr (show (P a.2).Nonempty from ⟨a.2,inc⟩)
        unfold cost
        omega
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have z := Int.mul_le_mul_of_nonneg_right (show (M.card:ℤ)≤(B.card:ℤ) by omega)
    (show 0≤2*((r:ℤ)+(B.card:ℤ)) by omega)
  exact left.trans (by simpa [mul_assoc,mul_left_comm,mul_comm] using z)

theorem sunflower_tied_upset_ordinary (U : Finset (Finset V)) (G : Finset V) (P : V→Finset V)
    (uG : ∀ B∈U,B⊆G) (covered : ∀ x∈G,x∈P x)
    (separated : ∀ A∈U,∀ x∈G,x∉A→Disjoint A (P x))
    (up : ∀ A∈U,∀ x∈G,A∪P x∈U) :
    0≤∑ B∈U, (2*(B.card:ℤ)-(G.card:ℤ)) := by
  classical
  have point (x : V) (xG : x∈G) : 0≤ordinaryBalance U x := by
    let N := U.filter (fun C => x∉C)
    let Y := U.filter (fun C => x∈C)
    have maps : ∀ C∈N,C∪P x∈Y := fun C c =>
      mem_filter.mpr ⟨up C (mem_filter.mp c).1 x xG,mem_union_right _ (covered x xG)⟩
    have inj : Set.InjOn (fun C => C∪P x) (↑N : Set (Finset V)) := by
      intro A a B b e
      have disA := separated A (mem_filter.mp a).1 x xG (mem_filter.mp a).2
      have disB := separated B (mem_filter.mp b).1 x xG (mem_filter.mp b).2
      have h := congrArg (fun C : Finset V => C\P x) e
      rwa [remove_appended_block A (P x) disA,remove_appended_block B (P x) disB] at h
    have cnt : N.card≤Y.card := card_le_card_of_injOn _ maps inj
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

theorem sunflower_tied_abstract_fiber_budget
    (J U : Finset (Finset V)) (G : Finset V) (P : V→Finset V) (r h : ℕ) (hpos : 1≤h)
    (jG : ∀ A∈J,A⊆G) (uG : ∀ A∈U,A⊆G) (covered : ∀ x∈G,x∈P x)
    (sepJ : ∀ A∈J,∀ x∈G,x∉A→Disjoint A (P x))
    (sepU : ∀ A∈U,∀ x∈G,x∉A→Disjoint A (P x))
    (add : ∀ A∈J,∀ x∈G,x∉A→A∪P x∈U)
    (same : ∀ A∈J,A.Nonempty→A∈U)
    (up : ∀ B∈U,∀ x∈G,B∪P x∈U) :
    (∑ A∈J,(2*((G.card:ℤ)-(A.card:ℤ))*((r:ℤ)+(A.card:ℤ)+1)+(A.card:ℤ))) ≤
      ∑ B∈U, (2*(B.card:ℤ)*((r:ℤ)+(h:ℤ)+(B.card:ℤ))-((G.card:ℤ)-(B.card:ℤ))) := by
  have w := sunflower_tied_extension_payment J U G P r jG covered sepJ add
  have self := sunflower_same_trace_payment J U same
  have upO := sunflower_tied_upset_ordinary U G P uG covered sepU up
  rw [sum_add_distrib]
  have pay : (∑ B∈U,2*(B.card:ℤ)*((r:ℤ)+(B.card:ℤ)))+(∑ B∈U,(B.card:ℤ)) ≤
      ∑ B∈U, (2*(B.card:ℤ)*((r:ℤ)+(h:ℤ)+(B.card:ℤ))-((G.card:ℤ)-(B.card:ℤ))) := by
    calc
      _ ≤ ((∑ B∈U,2*(B.card:ℤ)*((r:ℤ)+(B.card:ℤ)))+(∑ B∈U,(B.card:ℤ))) +
        (∑ B∈U, (2*(B.card:ℤ)-(G.card:ℤ))) := by omega
      _ = ∑ B∈U, (2*(B.card:ℤ)*((r:ℤ)+(B.card:ℤ)) + (B.card:ℤ) +
            (2*(B.card:ℤ)-(G.card:ℤ))) := by rw [sum_add_distrib,sum_add_distrib]
      _ ≤ _ := by
        apply sum_le_sum
        intro B _
        have hh := Int.mul_nonneg (show 0≤2*(B.card:ℤ) by omega)
          (show 0≤(h:ℤ)-1 by omega)
        ring_nf at hh ⊢
        omega
  exact (add_le_add w self).trans pay

#print axioms sunflower_tied_extension_payment
#print axioms sunflower_tied_abstract_fiber_budget
end UnionClosedBoundary
