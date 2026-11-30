import CardinalityWeightedRankComparison

namespace UnionClosedBoundary
open Finset
variable {V W : Type*}

/-- Normalize selected densities across an arbitrary biregular
incidence relation. Every selected left vertex promotes all its
neighbors on the right. -/
theorem biregular_density_le
    (L : Finset V) (H : Finset W) (l : Finset V) (h : Finset W)
    (lL : l⊆L) (hH : h⊆H) (E : V→W→Prop) [DecidableRel E]
    (c d : ℕ) (dp : 0<d)
    (leftD : ∀ A∈L,(H.filter (E A)).card=c)
    (rightD : ∀ B∈H,(L.filter (fun A => E A B)).card=d)
    (promote : ∀ A∈l,∀ B∈H,E A B→B∈h) :
    l.card*H.card≤h.card*L.card := by
  classical
  have double (X : Finset V) (Y : Finset W) :
      (∑ A∈X,((Y.filter (E A)).card:ℕ)) =
        ∑ B∈Y,((X.filter (fun A => E A B)).card:ℕ) := by
    calc
      _ = ∑ A∈X,∑ B∈Y,if E A B then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro A _
        simp only [sum_boole,Nat.cast_id]
      _ = ∑ B∈Y,∑ A∈X,if E A B then (1:ℕ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro B _
        simp only [sum_boole,Nat.cast_id]
  have complete : L.card*c=H.card*d := by
    have eq := double L H
    rw [sum_congr rfl leftD,sum_congr rfl rightD] at eq
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using eq
  have same (A : V) (a : A∈l) : (h.filter (E A)).card=c := by
    have eq : h.filter (E A)=H.filter (E A) := by
      ext B
      constructor
      · exact fun w => mem_filter.mpr ⟨hH (mem_filter.mp w).1,(mem_filter.mp w).2⟩
      · intro w
        obtain ⟨z,e⟩ := mem_filter.mp w
        exact mem_filter.mpr ⟨promote A a B z e,e⟩
    rw [eq,leftD A (lL a)]
  have partial' : l.card*c≤h.card*d := by
    have eq := double l h
    rw [sum_congr rfl same] at eq
    calc
      _ = ∑ B∈h,((l.filter (fun A => E A B)).card:ℕ) := by
        simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using eq
      _ ≤ ∑ _∈h,d := sum_le_sum (fun B bh =>
        (card_le_card (filter_subset_filter _ lL)).trans (rightD B (hH bh)).le)
      _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
  apply Nat.le_of_mul_le_mul_right _ dp
  calc
    (l.card*H.card)*d=(l.card*c)*L.card := by
      rw [Nat.mul_assoc,←complete]
      ac_rfl
    _ ≤ (h.card*d)*L.card := Nat.mul_le_mul_right _ partial'
    _ = _ := by ac_rfl

#print axioms biregular_density_le
end UnionClosedBoundary
