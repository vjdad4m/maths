import CardinalityWeightedModuleTrace

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If every allowed upper set is included, its density in its rank is
at least the density of the chosen lower sets in theirs. The proof
counts the regular incidence graph between two Boolean lattice ranks. -/
theorem powerset_layer_density_le
    (T : Finset V) (J : Finset (Finset V)) (s t : ℕ) (st : s≤t)
    (above : ∀ A∈J,∀ B∈T.powersetCard t,A⊆B→B∈J) :
    ((T.powersetCard s).filter (·∈J)).card*(T.powersetCard t).card ≤
    ((T.powersetCard t).filter (·∈J)).card*(T.powersetCard s).card := by
  classical
  let L := T.powersetCard s
  let H := T.powersetCard t
  let l := L.filter (·∈J)
  let h := H.filter (·∈J)
  let c := (T.card-s).choose (t-s)
  let d := t.choose s
  have lsub : l⊆L := filter_subset _ _
  have hsub : h⊆H := filter_subset _ _
  have fwd (A : Finset V) (a : A∈L) :
      (H.filter (A⊆·)).card=c := by
    obtain ⟨aT,as⟩ := mem_powersetCard.mp a
    exact (card_filter_powersetCard_subset A T t aT (as ▸ st)).trans (by rw [as])
  have back (B : Finset V) (b : B∈H) :
      (L.filter (·⊆B)).card=d := by
    obtain ⟨bT,bt⟩ := mem_powersetCard.mp b
    have e : L.filter (·⊆B)=B.powersetCard s := by
      ext A
      simp only [L,mem_filter,mem_powersetCard]
      exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨b,a⟩,fun ⟨ab,a⟩ => ⟨⟨ab.trans bT,a⟩,ab⟩⟩
    rw [e,card_powersetCard,bt]
  have double (X Y : Finset (Finset V)) :
      (∑ A∈X,((Y.filter (A⊆·)).card : ℕ))=
        ∑ B∈Y,((X.filter (·⊆B)).card : ℕ) := by
    calc
      _ = ∑ A∈X,∑ B∈Y,if A⊆B then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro A _
        simp only [sum_boole,Nat.cast_id]
      _ = ∑ B∈Y,∑ A∈X,if A⊆B then (1:ℕ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro B _
        simp only [sum_boole,Nat.cast_id]
  have complete : L.card*c=H.card*d := by
    have eq := double L H
    rw [sum_congr rfl fwd,sum_congr rfl back] at eq
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using eq
  have confined (A : Finset V) (a : A∈l) :
      (h.filter (A⊆·)).card=c := by
    have e : h.filter (A⊆·)=H.filter (A⊆·) := by
      ext B
      constructor
      · exact fun x => mem_filter.mpr ⟨hsub (mem_filter.mp x).1,(mem_filter.mp x).2⟩
      · intro x
        obtain ⟨b,ab⟩ := mem_filter.mp x
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨b,above A (mem_filter.mp a).2 B b ab⟩,ab⟩
    rw [e]
    exact fwd A (lsub a)
  have capacity (B : Finset V) (b : B∈h) :
      (l.filter (·⊆B)).card≤d :=
    (card_le_card (filter_subset_filter _ lsub)).trans (back B (hsub b)).le
  have limited : l.card*c≤h.card*d := by
    have eq := double l h
    rw [sum_congr rfl confined] at eq
    calc
      _ = ∑ B∈h,((l.filter (·⊆B)).card : ℕ) := by
        simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using eq
      _ ≤ ∑ _∈h,d := sum_le_sum capacity
      _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
  have dpos : 0<d := Nat.choose_pos st
  apply Nat.le_of_mul_le_mul_right _ dpos
  calc
    (l.card*H.card)*d = (l.card*c)*L.card := by
      rw [Nat.mul_assoc,←complete]
      ac_rfl
    _ ≤ (h.card*d)*L.card := Nat.mul_le_mul_right _ limited
    _ = _ := by ac_rfl

/-- Stability under every k-point union forces all larger supersets
of each included trace (k is positive). -/
theorem stable_all_k_supersets
    (T : Finset V) (J : Finset (Finset V)) (k : ℕ) (kp : 0<k)
    (stable : ∀ A∈J,∀ C∈T.powersetCard k,A∪C∈J)
    (A : Finset V) (a : A∈J) (B : Finset V) (bT : B⊆T) (kb : k≤B.card) (ab : A⊆B) :
    B∈J := by
  classical
  let C := B.powersetCard k
  have eq : C.biUnion id=B := by
    ext x
    constructor
    · intro h
      obtain ⟨S,s,xs⟩ := mem_biUnion.mp h
      exact (mem_powersetCard.mp s).1 xs
    · intro xB
      obtain ⟨S,xS,sB,sk⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr xB)
        (show ({x}:Finset V).card≤k by simpa using (Nat.succ_le_of_lt kp)) kb
      exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨sB,sk⟩,xS (mem_singleton_self x)⟩
  have j := stable_trace_generated J C (fun P p S s => stable P p S (powersetCard_mono bT s))
    A a (C.biUnion id) (mem_generatedFamily.mpr ⟨C,Subset.rfl,rfl⟩)
  rwa [eq,union_eq_right.mpr ab] at j

#print axioms powerset_layer_density_le
#print axioms stable_all_k_supersets
end UnionClosedBoundary
