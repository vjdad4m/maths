import DegreeTwoRainbow

namespace DegreeTwoRainbowLower
open Finset SimpleGraph DegreeTwoRainbow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem weighted_boundary (B : Finset V) (w : V→ℕ) :
    (∑ v∈B,∑ u∈G.neighborFinset v,w u) =
      ∑ u : V,((G.neighborFinset u)∩B).card*w u := by
  classical
  have E (v : V) : G.neighborFinset v=univ.filter (G.Adj v) := by
    ext x
    simp [G.mem_neighborFinset]
  calc
    _ = ∑ v∈B,∑ u : V,if G.Adj v u then w u else 0 := by
      apply sum_congr rfl
      intro v _
      rw [E,sum_filter]
    _ = ∑ u : V,∑ v∈B,if G.Adj v u then w u else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      rw [←sum_filter]
      have r : B.filter (fun v=>G.Adj v u)=(G.neighborFinset u)∩B := by
        ext t
        simp only [mem_filter,mem_inter,G.mem_neighborFinset]
        exact ⟨fun ⟨m,e⟩=>⟨e.symm,m⟩,fun ⟨e,m⟩=>⟨m,e.symm⟩⟩
      rw [r,sum_const,smul_eq_mul]

theorem rainbow_weight_lower (deg : ∀u,G.degree u≤2)
    {f : V→Finset (Fin 3)} (hf : Rainbow G f) :
    3*Fintype.card V≤4*(∑ u,(f u).card) := by
  classical
  let B := (univ : Finset V).filter fun v=>f v=∅
  let A := (univ : Finset V)\B
  let w (u : V) := (f u).card
  let indicator (u : V) : ℕ := if u∈A then 1 else 0
  let surplus (u : V) := w u-1
  let C := ∑ v∈B,∑ u∈G.neighborFinset v,indicator u
  let S := ∑ v∈B,∑ u∈G.neighborFinset v,surplus u
  let Y := ∑ u : V,surplus u
  have pos (u : V) : u∈A ↔ f u≠∅ := by simp [A,B]
  have sp (u : V) : w u=indicator u+surplus u := by
    by_cases h : u∈A
    · have h' : 0<w u := card_pos.mpr (nonempty_iff_ne_empty.mpr ((pos u).mp h))
      simp [indicator,h,surplus]
      omega
    · have h' : f u=∅ := by simpa [pos] using h
      simp [w,h',indicator,surplus,h]
  have dot : ∑ u : V,indicator u = A.card := by
    have e : (univ : Finset V).filter (fun u=>u∈A)=A := by simp
    change (∑ u : V,if u∈A then (1:ℕ) else 0)=A.card
    rw [←sum_filter,e,←card_eq_sum_ones]
  have TH : (∑ u : V,w u)=A.card+Y := by
    simp only [sp,sum_add_distrib,dot,Y]
  have AB : A.card+B.card=Fintype.card V := by
    rw [←card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ B)
  have cut_ge : 3*B.card≤C+S := by
    have lower (v : V) (hv : v∈B) : 3 ≤ ∑ u∈G.neighborFinset v,w u := by
      have u : (G.neighborFinset v).biUnion f=univ := by
        apply eq_univ_of_forall
        intro i
        obtain ⟨z,e,h⟩ := hf v (mem_filter.mp hv).2 i
        exact mem_biUnion.mpr ⟨z,(G.mem_neighborFinset v z).mpr e,h⟩
      have L := card_biUnion_le (s:=G.neighborFinset v) (t:=f)
      rw [u,card_univ,Fintype.card_fin] at L
      exact L
    calc
      _ = ∑ _v∈B,(3:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v∈B,∑ u∈G.neighborFinset v,w u := sum_le_sum lower
      _ = _ := by simp only [sp,sum_add_distrib,C,S]
  have N (u : V) : (((G.neighborFinset u)∩B)).card ≤ 2 := by
    apply (card_le_card inter_subset_left).trans
    rw [card_neighborFinset_eq_degree]
    exact deg u
  have so : S≤2*Y := by
    change (∑ v∈B,∑ u∈G.neighborFinset v,surplus u)≤_
    rw [weighted_boundary G B surplus]
    calc
      _ ≤ ∑ u : V,2*surplus u :=
        sum_le_sum fun u _=>Nat.mul_le_mul_right _ (N u)
      _ = _ := by rw [←mul_sum]
  have ca : C≤2*A.card := by
    change (∑ v∈B,∑ u∈G.neighborFinset v,indicator u)≤_
    rw [weighted_boundary G B indicator,←dot, mul_sum]
    exact sum_le_sum fun u _=>Nat.mul_le_mul_right _ (N u)
  have cb : C≤2*B.card := by
    calc
      _ ≤ ∑ v∈B,(G.neighborFinset v).card := by
        apply sum_le_sum
        intro v _
        rw [card_eq_sum_ones]
        apply sum_le_sum
        intro u _
        by_cases h : u∈A <;> simp [indicator,h]
      _ ≤ ∑ _v∈B,(2:ℕ) :=
        sum_le_sum fun v _=>by rw [card_neighborFinset_eq_degree]; exact deg v
      _ = _ := by simp [Nat.mul_comm]
  change 3*Fintype.card V≤4*(∑ u,w u)
  rw [TH]
  omega

theorem rainbow_number_lower (deg : ∀u,G.degree u≤2) :
    3*Fintype.card V≤4*rainbowNumber G 3 := by
  let A : Set ℕ := {n | ∃ f : V→Finset (Fin 3),(∑ u,(f u).card)=n ∧ Rainbow G f}
  let f : V→Finset (Fin 3) := fun _=>{0}
  have H : Rainbow G f := by intro v h; exact (singleton_ne_empty _ h).elim
  obtain ⟨g,e,hg⟩ := Nat.sInf_mem (s:=A) ⟨_,f,rfl,H⟩
  change _=rainbowNumber G 3 at e
  exact e ▸ rainbow_weight_lower G deg hg

#print axioms rainbow_weight_lower
#print axioms rainbow_number_lower
end DegreeTwoRainbowLower
