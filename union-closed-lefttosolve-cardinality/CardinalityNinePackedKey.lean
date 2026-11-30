import CardinalityNinePackedNoSixBoard
import CardinalityNineSevenPackedEncoding

namespace UnionClosedBoundary.NineMask
open Finset

structure PackedKey where
  ds : List ℕ
  r : ℕ
  k : ℕ
  deriving DecidableEq
instance : BEq PackedKey := ⟨fun a b => decide (a=b)⟩
instance : LawfulBEq PackedKey where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def packedDegree (s : List ℕ) (i : ℕ) : ℕ := s[i]!

def PackedKey.high (P : PackedKey) (o : ℕ) : List ℕ :=
  sevenPackedHigh o (packedDegree P.ds) P.r P.k

def trimPackedCore (o k : ℕ) : ℕ := k &&& (if o = 2 then 1 else if o = 3 then 11 else 63)

theorem trimPackedCore_agrees :
    ∀ o ∈ ([2,3,4] : List ℕ), ∀ k ∈ List.range 64, packedCore o (trimPackedCore o k) = packedCore o k :=
  by decide +kernel
theorem trimPackedCore_bound :
    ∀ o ∈ ([2,3,4] : List ℕ), ∀ k ∈ List.range 64, trimPackedCore o k < 64 :=
  by decide +kernel
theorem trimPackedCore_fixed :
    ∀ o ∈ ([2,3,4] : List ℕ), ∀ k ∈ List.range 64, trimPackedCore o (trimPackedCore o k) = trimPackedCore o k :=
  by decide +kernel

def packedDegrees : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, s => (List.range (s+1)).flatMap fun a => (packedDegrees n (s-a)).map fun t => a::t

theorem mem_packedDegrees (s : List ℕ) (cap : ℕ) (h : s.sum ≤ cap) :
    s ∈ packedDegrees s.length cap := by
  induction s generalizing cap with
  | nil => simp [packedDegrees]
  | cons a s ih =>
    simp only [List.sum_cons] at h
    apply List.mem_flatMap.mpr
    exact ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨s,ih _ (by omega),rfl⟩⟩

def degreePrefix (d : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map d

theorem degreePrefix_length (d : ℕ → ℕ) (n : ℕ) : (degreePrefix d n).length = n := by
  simp [degreePrefix]
theorem degreePrefix_sum (d : ℕ → ℕ) (n : ℕ) : (degreePrefix d n).sum = blockPrefix d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [degreePrefix,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,add_zero]
    have h := blockPrefix_succ d n
    rw [h,← ih]
    rfl
theorem packedDegree_prefix (d : ℕ → ℕ) (n i : ℕ) (hi : i<n) :
    packedDegree (degreePrefix d n) i = d i := by
  have hix : i < (degreePrefix d n).length := by rwa [degreePrefix_length]
  rw [packedDegree,getElem!_pos (degreePrefix d n) i hix]
  simp [degreePrefix]

theorem blockPrefix_congr_below (d e : ℕ → ℕ) (n : ℕ) (he : ∀ i<n, d i = e i) :
    blockPrefix d n = blockPrefix e n :=
  sum_congr rfl (fun i hi => he i (mem_range.mp hi))

theorem packed_spokes_congr (d e : ℕ → ℕ) (o : ℕ) (h : ∀ i<o, d i = e i) :
    packedSpokes o d = packedSpokes o e := by
  unfold packedSpokes
  apply List.flatMap_congr
  intro i hi
  have il := List.mem_range.mp hi
  rw [h _ il,blockPrefix_congr_below d e i (fun j hj => h _ (hj.trans il))]

theorem packed_edges_congr (d e : ℕ → ℕ) (o r k k' : ℕ)
    (h : ∀ i<o, d i = e i) (hk : packedCore o k = packedCore o k') :
    sevenPackedEdges o d r k = sevenPackedEdges o e r k' := by
  unfold sevenPackedEdges packedMatch
  rw [hk,packed_spokes_congr d e o h,blockPrefix_congr_below d e o h]

/-- The credit threshold leaves only the specified low-count boards. -/
def sparseSeptCap (o : ℕ) : ℕ := if o=2 then 5 else if o=3 then 4 else 2

def packedKeys (o : ℕ) : List PackedKey :=
  ((List.range 4).filter fun r => o+2*r ≤ 9).flatMap fun r =>
    (packedDegrees o (9-o-2*r)).flatMap fun d =>
      ((List.range 64).filter fun k =>
        trimPackedCore o k = k ∧
        2 ≤ (sevenPackedEdges o (packedDegree d) r k).toFinset.card ∧
        (sevenPackedEdges o (packedDegree d) r k).toFinset.card ≤ sparseSeptCap o).map fun k => ⟨d,r,k⟩

def packedKeysAt (o first : ℕ) : List PackedKey :=
  (packedKeys o).filter fun z => packedDegree z.ds 0 = first

theorem packedKey_of_profile (o r k : ℕ) (d : ℕ → ℕ) (ho : o ∈ ([2,3,4] : List ℕ))
    (hk : k<64) (space : o+blockPrefix d o+2*r ≤ 9)
    (lo : 2 ≤ (sevenPackedEdges o d r k).toFinset.card)
    (hi : (sevenPackedEdges o d r k).toFinset.card ≤ sparseSeptCap o) :
    ∃ P ∈ packedKeys o, P.high o = sevenPackedHigh o d r k ∧ packedDegree P.ds 0 ≤ 7 := by
  let D := degreePrefix d o
  let t := trimPackedCore o k
  let P : PackedKey := ⟨D,r,t⟩
  have hb : k ∈ List.range 64 := List.mem_range.mpr hk
  have eb := packed_edges_congr (packedDegree D) d o r t k
    (fun i hi => packedDegree_prefix d o i hi) (trimPackedCore_agrees o ho k hb)
  have o2 : 2 ≤ o := by simp at ho; omega
  have deg : D ∈ packedDegrees o (9-o-2*r) := by
    have v : D.sum ≤ 9-o-2*r := by rw [degreePrefix_sum]; omega
    simpa only [D,degreePrefix_length] using mem_packedDegrees D _ v
  refine ⟨P,?_,?_,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨r,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩,
      List.mem_flatMap.mpr ⟨D,deg,List.mem_map.mpr ⟨t,?_,rfl⟩⟩⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (trimPackedCore_bound o ho k hb),decide_eq_true ?_⟩
    exact ⟨trimPackedCore_fixed o ho k hb,by rwa [eb],by rwa [eb]⟩
  · unfold PackedKey.high sevenPackedHigh
    change 511 :: (_ ++ (sevenPackedEdges o (packedDegree D) r t).map _) = _
    rw [eb]
  · rw [packedDegree_prefix _ _ _ (by omega)]
    have e : blockPrefix d 1 = blockPrefix d 0 + d 0 := blockPrefix_succ d 0
    have p : blockPrefix d 1 ≤ blockPrefix d o := blockPrefix_mono d (by omega)
    have z : blockPrefix d 0 = 0 := rfl
    omega

structure PackedResolved where
  H : List ℕ
  data : PackedBoardData
  check : packedBoardValid H data

structure PackedRow (o : ℕ) where
  key : PackedKey
  target : PackedResolved
  perm : MaskRewire
  fit : rewireFits (key.high o) target.H perm

end UnionClosedBoundary.NineMask
