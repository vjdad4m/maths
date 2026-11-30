import CardinalityNinePartitionMarks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask
open Finset

def interval (a n : ℕ) : Finset (Fin 9) :=
  univ.filter (fun i => a ≤ i.val ∧ i.val < a+n)

theorem interval_card (a n : ℕ) (h : a+n ≤ 9) : (interval a n).card = n := by
  let e : Fin n ↪ Fin 9 := ⟨fun i => ⟨a+i.val,by have := i.isLt; omega⟩,by
    intro A B eq
    apply Fin.ext
    have c := congrArg (fun z : Fin 9 => z.val) eq
    change a+A.val = a+B.val at c
    omega⟩
  have eq : interval a n = (univ : Finset (Fin n)).map e := by
    ext i
    simp only [interval,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨h1,h2⟩
      let j : Fin n := ⟨i.val-a,by omega⟩
      refine mem_map.mpr ⟨j,mem_univ _,?_⟩
      apply Fin.ext
      change a+(i.val-a) = i.val
      omega
    · intro hh
      obtain ⟨j,_,rfl⟩ := mem_map.mp hh
      change a ≤ a+j.val ∧ a+j.val < a+n
      have := j.isLt
      omega
  rw [eq,card_map,card_univ,Fintype.card_fin]

theorem interval_prefix {a m n : ℕ} (h : m ≤ n) : interval a m ⊆ interval a n := by
  intro i hi
  obtain ⟨_,lo,up⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,lo,by omega⟩

theorem interval_disjoint {a b m n : ℕ} (h : a+m ≤ b) :
    Disjoint (interval a m) (interval b n) := by
  apply Finset.disjoint_left.mpr
  intro i ha hb
  have up := (mem_filter.mp ha).2.2
  have lo := (mem_filter.mp hb).2.1
  omega

theorem interval_bits_table : ∀ a n : Fin 10, a.val+n.val ≤ 9 →
    bits (interval a.val n.val) = ((2^n.val-1) <<< a.val) := by decide +kernel

theorem interval_bits (a n : ℕ) (h : a+n ≤ 9) :
    bits (interval a n) = ((2^n-1) <<< a) :=
  interval_bits_table ⟨a,by omega⟩ ⟨n,by omega⟩ h

def rankMarkLane (d p j : ℕ) (i : Fin 4) : ℕ × ℕ :=
  if i.val = 0 then (0,p) else if i.val = 1 then (p,d-p)
  else if i.val = 2 then (d,j) else (d+j,9-(d+j))

def rankMarkFull (d p j : ℕ) (i : Fin 4) : Finset (Fin 9) :=
  interval (rankMarkLane d p j i).1 (rankMarkLane d p j i).2

def rankMarkerMask (d p j : ℕ) : ℕ := (2^p-1) ||| ((2^j-1) <<< d)

def rankAnchorMask (d p j u v w z : ℕ) : ℕ :=
  (2^u-1) ||| ((2^v-1) <<< p) ||| ((2^w-1) <<< d) ||| ((2^z-1) <<< (d+j))

theorem rank_lane_end (d p j : ℕ) (hp : p ≤ d) (hj : d+j ≤ 9) (i : Fin 4) :
    (rankMarkLane d p j i).1 + (rankMarkLane d p j i).2 ≤ 9 := by
  fin_cases i <;> simp [rankMarkLane] <;> omega

theorem rank_lane_disjoint (d p j : ℕ) (hp : p ≤ d) (_hj : d+j ≤ 9)
    (i k : Fin 4) (ne : i ≠ k) : Disjoint (rankMarkFull d p j i) (rankMarkFull d p j k) := by
  have ordered (a b : Fin 4) (h : a < b) :
      (rankMarkLane d p j a).1 + (rankMarkLane d p j a).2 ≤ (rankMarkLane d p j b).1 := by
    fin_cases a <;> fin_cases b <;> simp [rankMarkLane] at h ⊢ <;> omega
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact interval_disjoint (ordered _ _ lt)
  · exact (interval_disjoint (ordered _ _ gt)).symm

end UnionClosedBoundary.NineMask

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 6500 in
/-- Normalize a large set D, all octic omission points X, and a selected
anchor P. The anchor is placed in the prefixes of the four cells of the
partition determined by D and X. -/
theorem encode_nine_rank_and_marker_anchor
    (U D X P : Finset V) (hU : U.card = 9)
    (du : D ⊆ U) (xu : X ⊆ U) (pu : P ⊆ U) :
    let O := U \ D
    let d := D.card
    let p := (D ∩ X).card
    let j := (O ∩ X).card
    let a := ((D ∩ X) ∩ P).card
    let b := ((D \ X) ∩ P).card
    let c := ((O ∩ X) ∩ P).card
    let e := ((O \ X) ∩ P).card
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ x < 512, ∃ A ⊆ U, enc A = x) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A B, enc (A ∩ B) = enc A &&& enc B) ∧
      enc D = 2^d-1 ∧ enc X = rankMarkerMask d p j ∧
      enc P = rankAnchorMask d p j a b c e := by
  classical
  let O := U \ D
  let d := D.card
  let p := (D ∩ X).card
  let j := (O ∩ X).card
  let G (i : Fin 4) : Finset V :=
    if i.val = 0 then D ∩ X else if i.val = 1 then D \ X else if i.val = 2 then O ∩ X else O \ X
  have rO : O.card = 9-d := by rw [card_sdiff_of_subset du,hU]
  have dc : d ≤ 9 := (card_le_card du).trans_eq hU
  have hp : p ≤ d := card_le_card inter_subset_left
  have hJ : j ≤ 9-d := (card_le_card inter_subset_left).trans_eq rO
  have hj : d+j ≤ 9 := by omega
  have sg (i : Fin 4) : G i ⊆ U := by
    fin_cases i
    · exact inter_subset_left.trans du
    · exact sdiff_subset.trans du
    · exact inter_subset_left.trans (sdiff_subset : O ⊆ U)
    · exact sdiff_subset.trans (sdiff_subset : O ⊆ U)
  have dg (i k : Fin 4) (ne : i ≠ k) : Disjoint (G i) (G k) := by
    apply Finset.disjoint_left.mpr
    intro x xi xk
    fin_cases i <;> fin_cases k
    all_goals try exact ne rfl
    all_goals norm_num [G,O] at xi xk
    all_goals tauto
  have sizes (i : Fin 4) : (G i).card = (rankMarkLane d p j i).2 := by
    fin_cases i
    · rfl
    · change (D \ X).card = d-p
      have e : D \ X = D \ (D ∩ X) := by ext x; simp
      rw [e,card_sdiff_of_subset inter_subset_left]
    · rfl
    · change (O \ X).card = 9-(d+j)
      have e : O \ X = O \ (O ∩ X) := by ext x; simp
      rw [e,card_sdiff_of_subset inter_subset_left,rO]
      omega
  let T (i : Fin 4) := interval (rankMarkLane d p j i).1 (G i ∩ P).card
  have pre (i : Fin 4) : (G i ∩ P).card ≤ (rankMarkLane d p j i).2 :=
    (card_le_card inter_subset_left).trans_eq (sizes i)
  have tel (i : Fin 4) : (rankMarkLane d p j i).1+(G i ∩ P).card ≤ 9 :=
    (Nat.add_le_add_left (pre i) _).trans (rank_lane_end d p j hp hj i)
  obtain ⟨f,lim,rank,surj,join,inj,inter,mark,anc⟩ :=
    encode_nine_regions_and_marks U P hU G (rankMarkFull d p j) T sg dg
      (rank_lane_disjoint d p j hp hj) (fun i => interval_prefix (pre i))
      (fun i => (sizes i).trans (interval_card _ _ (rank_lane_end d p j hp hj i)).symm)
      (fun i => (interval_card _ _ (tel i)).symm)
  have B (i : Fin 4) := (mark i).trans (interval_bits _ _ (rank_lane_end d p j hp hj i))
  have L (i : Fin 4) := (anc i).trans (interval_bits _ _ (tel i))
  have dsplit : D = (D ∩ X) ∪ (D \ X) := by ext x; simp; tauto
  have xsplit : X = (D ∩ X) ∪ (O ∩ X) := by
    ext x
    simp only [mem_union,mem_inter,O,mem_sdiff]
    constructor
    · intro hx
      by_cases e : x ∈ D
      · exact Or.inl ⟨e,hx⟩
      · exact Or.inr ⟨⟨xu hx,e⟩,hx⟩
    · rintro (r|r) <;> exact r.2
  have psplit : P = ((D ∩ X) ∩ P) ∪ ((D \ X) ∩ P) ∪ ((O ∩ X) ∩ P) ∪ ((O \ X) ∩ P) := by
    ext x
    simp only [mem_union,mem_inter,O,mem_sdiff]
    constructor
    · intro hx
      have u := pu hx
      tauto
    · tauto
  change ∃ enc : Finset V → ℕ, _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    enc D = 2^d-1 ∧ enc X = rankMarkerMask d p j ∧ enc P = _
  refine ⟨f,lim,rank,surj,join,inj,inter,?_,?_,?_⟩
  · have b0 : f (D ∩ X) = ((2^p-1) <<< 0) := B 0
    have b1 : f (D \ X) = ((2^(d-p)-1) <<< p) := B 1
    conv_lhs => rw [dsplit,join,b0,b1]
    have slab : ∀ d p : Fin 10, p.val ≤ d.val →
        ((2^p.val-1) ||| ((2^(d.val-p.val)-1) <<< p.val)) = 2^d.val-1 := by decide +kernel
    change ((2^p-1) ||| ((2^(d-p)-1) <<< p)) = 2^d-1
    exact slab ⟨d,by omega⟩ ⟨p,by omega⟩ hp
  · have b0 : f (D ∩ X) = ((2^p-1) <<< 0) := B 0
    have b2 : f (O ∩ X) = ((2^j-1) <<< d) := B 2
    conv_lhs => rw [xsplit,join,b0,b2]
    simp [rankMarkerMask]
  · have a : f ((D ∩ X) ∩ P) = ((2^((D ∩ X) ∩ P).card-1) <<< 0) := L 0
    have b : f ((D \ X) ∩ P) = ((2^((D \ X) ∩ P).card-1) <<< p) := L 1
    have c : f ((O ∩ X) ∩ P) = ((2^((O ∩ X) ∩ P).card-1) <<< d) := L 2
    have e : f ((O \ X) ∩ P) = ((2^((O \ X) ∩ P).card-1) <<< (d+j)) := L 3
    conv_lhs => rw [psplit,join,join,join,a,b,c,e]
    simp [rankAnchorMask,p,d,j,O]

#print axioms encode_nine_rank_and_marker_anchor
end UnionClosedBoundary
