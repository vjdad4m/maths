import CardinalityPrivateMultipartiteReference
import CardinalityPrivateEdgeTied

namespace UnionClosedBoundary
open Finset

def multi_selection_equiv {k : ℕ} (size : Fin k→ℕ) :
    MultiChoice size ≃ Finset (MultiVertex size) where
  toFun := multi_selection
  invFun := multi_part
  left_inv A := funext (multi_part_selection A)
  right_inv := multi_selection_parts

private theorem multi_product_choice_mass {k : ℕ} (size : Fin k→ℕ) (act : Finset (Fin k))
    (A : MultiChoice size) :
    (∏ i,multiChoiceMass size act i (A i)) =
      if multi_active (multi_selection A)=act then
        (2:ℚ)^(Fintype.card (MultiVertex size)-(multi_selection A).card) else 0 := by
  classical
  have isActive (i : Fin k) : i∈multi_active (multi_selection A) ↔ (A i).card<size i := by
    simp [multi_active]
  by_cases eq : multi_active (multi_selection A)=act
  · rw [if_pos eq]
    have each (i : Fin k) : multiChoiceMass size act i (A i)=(2:ℚ)^(size i-(A i).card) := by
      unfold multiChoiceMass multiRankMass
      apply if_pos
      rw [←eq]
      by_cases h : (A i).card<size i
      · simp [h,(isActive i).mpr h]
      · have hi : i∉multi_active (multi_selection A) := fun z => h ((isActive i).mp z)
        simp [h,hi]
    simp only [each,prod_pow_eq_pow_sum]
    have s (i : Fin k) : (A i).card≤size i := by simpa using card_le_card (subset_univ (A i))
    have sum := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => Nat.sub_add_cancel (s i))
    rw [sum_add_distrib,←multi_selection_card A,←multi_vertex_count size] at sum
    rw [show (∑ i,(size i-(A i).card))=Fintype.card (MultiVertex size)-(multi_selection A).card by omega]
  · rw [if_neg eq]
    have missing : ∃ i : Fin k,decide ((A i).card<size i)≠decide (i∈act) := by
      by_contra! h
      apply eq
      ext i
      exact (isActive i).trans (by
        constructor
        · intro p
          exact of_decide_eq_true ((h i).symm.trans (decide_eq_true p))
        · intro p
          exact of_decide_eq_true ((h i).trans (decide_eq_true p)))
    obtain ⟨i,p⟩ := missing
    apply prod_eq_zero (mem_univ i)
    simp [multiChoiceMass,multiRankMass,p]

private theorem multi_conditioned_layer_pay {k : ℕ} (size : Fin k→ℕ)
    (big : ∀ i,4≤size i) (act : Finset (Fin k))
    (J : Finset (Finset (MultiCoordinate size)))
    (stable : ∀ A∈J,∀ C∈privateEdgeModule multiEndpoints,A∪C∈J)
    (w : MultiChoice size→ℤ)
    (mono : ∀ A B,(∀ i,(A i).card≤(B i).card)→w A≤w B)
    (base : 0≤ratPiSum (multiChoiceMass size act) (fun A => (w A:ℚ))) :
    0≤∑ S∈(univ:Finset (Finset (MultiVertex size))).filter (fun S => multi_active S=act),
      ((privateEdgeLayer multiEndpoints J S).card:ℤ)*w (multi_part S) := by
  classical
  let c := multiChoiceMass size act
  let f (A : MultiChoice size) : ℚ := (privateEdgeNormalizedLayer multiEndpoints J (multi_selection A):ℕ)
  let g (A : MultiChoice size) : ℚ := w A
  have monoF : Monotone f := by
    intro A B ab
    have inc := private_edge_normalized_layer_mono multiEndpoints J stable (multi_selection_mono A B ab)
    dsimp [f]
    exact_mod_cast inc
  have monoG (A B : MultiChoice size) (m : ∀ i,(A i).card≤(B i).card) : g A≤g B := by
    dsimp [g]
    exact_mod_cast mono A B m
  have c0 (i : Fin k) (A : Finset (Fin (size i))) : 0≤c i A := multi_rank_mass_nonneg _ _ _
  have cA (i : Fin k) : ratMixedAssociated (c i) Finset.card :=
    rat_boolean_mixed_associated (size i) _ (multi_rank_mass_nonneg _ _)
  have pay := rat_pi_mixed_score_nonnegative c (fun _ => Finset.card) c0 cA
    (multi_conditioned_mass_pos size act big) f g monoF monoG (fun _ => Nat.cast_nonneg _) base
  let R := (univ:Finset (Finset (MultiVertex size))).filter (fun S => multi_active S=act)
  let cost (S : Finset (MultiVertex size)) : ℚ :=
    ((privateEdgeLayer multiEndpoints J S).card:ℚ)*(w (multi_part S):ℚ)
  let N := Fintype.card (MultiVertex size)
  have cut : ratPiSum c (fun A => f A*g A)=(2:ℚ)^N*(∑ S∈R,cost S) := by
    unfold ratPiSum
    rw [←(multi_selection_equiv size).symm.sum_comp,mul_sum, sum_filter]
    apply sum_congr rfl
    intro S _
    dsimp only [multi_selection_equiv,Equiv.coe_fn_symm_mk]
    rw [multi_product_choice_mass, multi_selection_parts]
    dsimp only [c] at *
    by_cases e : multi_active S=act
    · rw [if_pos e,if_pos e]
      have sz : S.card≤N := by simpa [N] using card_le_card (subset_univ S)
      dsimp [f,g,cost,privateEdgeNormalizedLayer]
      rw [multi_selection_parts, Nat.cast_mul,Nat.cast_pow]
      simp only [Nat.cast_ofNat]
      have p : (2:ℚ)^(N-S.card)*(2:ℚ)^S.card=(2:ℚ)^N := by
        rw [←pow_add,Nat.sub_add_cancel sz]
      rw [←p]
      ring
    · rw [if_neg e,if_neg e,zero_mul]
  rw [cut] at pay
  have pp : 0<(2:ℚ)^N := by positivity
  have nonneg := nonneg_of_mul_nonneg_right pay pp
  dsimp only [cost] at nonneg
  exact_mod_cast nonneg

theorem multi_board_selection_pay {k : ℕ} (size : Fin k→ℕ) (big : ∀ i,4≤size i)
    (J : Finset (Finset (MultiCoordinate size)))
    (stable : ∀ A∈J,∀ C∈privateEdgeModule multiEndpoints,A∪C∈J)
    (w : MultiChoice size→ℤ)
    (mono : ∀ A B,(∀ i,(A i).card≤(B i).card)→w A≤w B)
    (base : ∀ act,0≤ratPiSum (multiChoiceMass size act) (fun A => (w A:ℚ))) :
    0≤∑ S∈(univ:Finset (Finset (MultiVertex size))).filter (fun S => 2≤(multi_active S).card),
      ((privateEdgeLayer multiEndpoints J S).card:ℤ)*w (multi_part S) := by
  classical
  let R := (univ:Finset (Finset (MultiVertex size))).filter (fun S => 2≤(multi_active S).card)
  let A := (univ:Finset (Finset (Fin k))).filter (fun S => 2≤S.card)
  let weight (S : Finset (MultiVertex size)) : ℤ :=
    ((privateEdgeLayer multiEndpoints J S).card:ℤ)*w (multi_part S)
  have hits : ∀ S∈R,multi_active S∈A := by
    intro S hs
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
  change 0≤∑ S∈R,weight S
  rw [←sum_fiberwise_of_maps_to hits weight]
  apply sum_nonneg
  intro act m
  have eq : R.filter (fun S => multi_active S=act)=
      (univ:Finset (Finset (MultiVertex size))).filter (fun S => multi_active S=act) := by
    ext S
    simp only [R,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun e => ⟨e.symm ▸ (mem_filter.mp m).2,e⟩⟩
  rw [eq]
  exact multi_conditioned_layer_pay size big act J stable w mono (base act)

#print axioms multi_board_selection_pay
end UnionClosedBoundary
