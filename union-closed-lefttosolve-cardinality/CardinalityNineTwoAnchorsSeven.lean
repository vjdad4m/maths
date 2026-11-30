import CardinalityNineDoubleAnchor

namespace UnionClosedBoundary.NineMask
open Finset

def allPrefixCodes : List (ℕ × ℕ) → List ℕ
  | [] => [0]
  | (lo,n)::xs => (List.range (n+1)).flatMap (fun a => (allPrefixCodes xs).map (fun c => ((2^a-1) <<< lo) ||| c))

theorem prefix_code_mem {lo n a c : ℕ} {xs : List (ℕ × ℕ)} (m : a ≤ n)
    (h : c ∈ allPrefixCodes xs) : ((2^a-1) <<< lo) ||| c ∈ allPrefixCodes ((lo,n)::xs) :=
  List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨c,h,rfl⟩⟩

def rankCutPart (d p j a : ℕ) (i : Fin 4) : ℕ :=
  let g := rankMarkLane d p j i
  width (a &&& ((2^g.2-1) <<< g.1))

def rankSplitLane (d p j a : ℕ) (i : Fin 4) (b : Bool) : ℕ × ℕ :=
  let g := rankMarkLane d p j i
  let k := rankCutPart d p j a i
  (subOffset g.1 k b,subLength g.2 k b)

def rankTwoAnchorCodes (d p j a : ℕ) : List ℕ :=
  allPrefixCodes
    [rankSplitLane d p j a 0 true,rankSplitLane d p j a 0 false,
     rankSplitLane d p j a 1 true,rankSplitLane d p j a 1 false,
     rankSplitLane d p j a 2 true,rankSplitLane d p j a 2 false,
     rankSplitLane d p j a 3 true,rankSplitLane d p j a 3 false]

end UnionClosedBoundary.NineMask

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 9500 in
set_option maxHeartbeats 1500000 in
/-- A seven-set and the octic markers define four lanes. First normalize a
six-set within those lanes; a second anchor can be normalized within all
eight halves without changing the first one's code. -/
theorem encode_nine_seven_marked_two_anchors
    (U D X S P : Finset V) (hU : U.card = 9) (d7 : D.card = 7)
    (du : D ⊆ U) (xu : X ⊆ U) (su : S ⊆ U) (pu : P ⊆ U) :
    let O := U \ D
    let p := (D ∩ X).card
    let j := (O ∩ X).card
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ x < 512, ∃ A ⊆ U, enc A = x) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A B, enc (A ∩ B) = enc A &&& enc B) ∧
      enc D = 127 ∧ enc X = rankMarkerMask 7 p j ∧
      enc S = rankAnchorMask 7 p j ((D ∩ X) ∩ S).card ((D \ X) ∩ S).card
        ((O ∩ X) ∩ S).card ((O \ X) ∩ S).card ∧
      enc P ∈ rankTwoAnchorCodes 7 p j (enc S) := by
  classical
  let O := U \ D
  let p := (D ∩ X).card
  let j := (O ∩ X).card
  let G (i : Fin 4) : Finset V :=
    if i.val = 0 then D ∩ X else if i.val = 1 then D \ X else if i.val = 2 then O ∩ X else O \ X
  let lo (i : Fin 4) := (rankMarkLane 7 p j i).1
  let n (i : Fin 4) := (rankMarkLane 7 p j i).2
  have o2 : O.card = 2 := by rw [card_sdiff_of_subset du,hU,d7]
  have hp : p ≤ 7 := (card_le_card inter_subset_left).trans_eq d7
  have hj : 7+j ≤ 9 := by
    have pp : j ≤ 2 := (card_le_card inter_subset_left).trans_eq o2
    omega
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
  have sizes (i : Fin 4) : (G i).card = n i := by
    fin_cases i
    · rfl
    · change (D \ X).card = 7-p
      have e : D \ X = D \ (D ∩ X) := by ext x; simp
      rw [e,card_sdiff_of_subset inter_subset_left,d7]
    · rfl
    · change (O \ X).card = 9-(7+j)
      have e : O \ X = O \ (O ∩ X) := by ext x; simp
      rw [e,card_sdiff_of_subset inter_subset_left,o2]
      omega
  obtain ⟨f,lim,rank,surj,join,inj,inter,Gcode,Scode,Pcode⟩ :=
    encode_nine_nested_region_anchors U S P hU G lo n sg dg
      (rank_lane_disjoint 7 p j hp hj) sizes (rank_lane_end 7 p j hp hj)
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
  have G0 : f (D ∩ X) = (2^p-1) <<< 0 := Gcode (0 : Fin 4)
  have G1 : f (D \ X) = (2^(7-p)-1) <<< p := Gcode (1 : Fin 4)
  have G2 : f (O ∩ X) = (2^j-1) <<< 7 := Gcode (2 : Fin 4)
  have eD : f D = 127 := by
    rw [dsplit,join,G0,G1]
    have e := interval_split_bits 0 p (7-p) (by omega)
    simpa [show p+(7-p) = 7 by omega] using e
  have eX : f X = rankMarkerMask 7 p j := by rw [xsplit,join,G0,G2]; simp [rankMarkerMask]
  have sCover : S = (G 0 ∩ S) ∪ (G 1 ∩ S) ∪ (G 2 ∩ S) ∪ (G 3 ∩ S) := by
    change S = ((D ∩ X) ∩ S) ∪ ((D \ X) ∩ S) ∪ ((O ∩ X) ∩ S) ∪ ((O \ X) ∩ S)
    ext x
    have h (hx : x ∈ S) : x ∈ U := su hx
    simp only [mem_union,mem_inter,mem_sdiff,O]
    tauto
  have eS : f S = rankAnchorMask 7 p j ((D ∩ X) ∩ S).card ((D \ X) ∩ S).card
        ((O ∩ X) ∩ S).card ((O \ X) ∩ S).card := by
    conv_lhs => rw [sCover,join,join,join,Scode 0,Scode 1,Scode 2,Scode 3]
    simp [lo,G,rankMarkLane,rankAnchorMask,O]
  refine ⟨f,lim,rank,surj,join,inj,inter,eD,eX,eS,?_⟩
  let s (i : Fin 4) := (G i ∩ S).card
  have sx (i : Fin 4) : rankCutPart 7 p j (f S) i = s i := by
    unfold rankCutPart
    have hl : ((2^n i-1) <<< lo i) = f (G i) := (Gcode i).symm
    change width (f S &&& ((2^n i-1) <<< lo i)) = _
    rw [hl,← inter,inter_comm,rank _ (inter_subset_left.trans (sg i))]
  let K (i : Fin 4) (b : Bool) := if b then G i ∩ S else G i \ S
  let r (i : Fin 4) (b : Bool) := (K i b ∩ P).card
  have le (i : Fin 4) (b : Bool) : r i b ≤ subLength (n i) (s i) b := by
    have q := card_le_card (inter_subset_left : K i b ∩ P ⊆ K i b)
    cases b
    · change r i false ≤ n i-s i
      have a : (K i false).card = n i-s i := by
        change (G i \ S).card = _
        have dd : G i \ S = G i \ (G i ∩ S) := by ext z; simp
        rw [dd,card_sdiff_of_subset inter_subset_left,sizes i]
      exact q.trans_eq a
    · exact q
  have cf (i : Fin 4) (b : Bool) :
      f (K i b ∩ P) = (2^r i b-1) <<< subOffset (lo i) (s i) b := Pcode i b
  have slo (i : Fin 4) (b : Bool) :
      rankSplitLane 7 p j (f S) i b = (subOffset (lo i) (s i) b,subLength (n i) (s i) b) := by
    unfold rankSplitLane
    rw [sx]
  have eP : P = K 0 true ∩ P ∪ K 0 false ∩ P ∪ K 1 true ∩ P ∪ K 1 false ∩ P ∪
      K 2 true ∩ P ∪ K 2 false ∩ P ∪ K 3 true ∩ P ∪ K 3 false ∩ P := by
    change P = ((D ∩ X) ∩ S) ∩ P ∪ ((D ∩ X) \ S) ∩ P ∪
      ((D \ X) ∩ S) ∩ P ∪ ((D \ X) \ S) ∩ P ∪
      ((O ∩ X) ∩ S) ∩ P ∪ ((O ∩ X) \ S) ∩ P ∪
      ((O \ X) ∩ S) ∩ P ∪ ((O \ X) \ S) ∩ P
    ext x
    have h (hx : x ∈ P) : x ∈ U := pu hx
    simp only [mem_union,mem_inter,mem_sdiff,O]
    tauto
  have same : f P =
      ((2^r 0 true-1) <<< subOffset (lo 0) (s 0) true) |||
      ((2^r 0 false-1) <<< subOffset (lo 0) (s 0) false) |||
      ((2^r 1 true-1) <<< subOffset (lo 1) (s 1) true) |||
      ((2^r 1 false-1) <<< subOffset (lo 1) (s 1) false) |||
      ((2^r 2 true-1) <<< subOffset (lo 2) (s 2) true) |||
      ((2^r 2 false-1) <<< subOffset (lo 2) (s 2) false) |||
      ((2^r 3 true-1) <<< subOffset (lo 3) (s 3) true) |||
      ((2^r 3 false-1) <<< subOffset (lo 3) (s 3) false) := by
    conv_lhs => rw [eP]
    simp only [join,cf]
  change f P ∈ rankTwoAnchorCodes 7 p j (f S)
  unfold rankTwoAnchorCodes
  simp only [slo]
  rw [same]
  simp only [Nat.or_assoc]
  let ofs (i : Fin 4) (z : Bool) := subOffset (lo i) (s i) z
  let len (i : Fin 4) (z : Bool) := subLength (n i) (s i) z
  let bit (i : Fin 4) (z : Bool) := ((2^r i z-1) <<< ofs i z)
  have e7 : (bit 3 false ||| 0) ∈ allPrefixCodes [(ofs 3 false,len 3 false)] :=
    prefix_code_mem (lo := ofs 3 false) (n := len 3 false) (a := r 3 false)
      (c := 0) (xs := []) (le 3 false) (by simp [allPrefixCodes])
  have e6 : (bit 3 true ||| (bit 3 false ||| 0)) ∈ allPrefixCodes [(ofs 3 true,len 3 true), (ofs 3 false,len 3 false)] :=
    prefix_code_mem (lo := ofs 3 true) (n := len 3 true) (a := r 3 true)
      (c := (bit 3 false ||| 0)) (xs := [(ofs 3 false,len 3 false)]) (le 3 true) e7
  have e5 : (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0))) ∈ allPrefixCodes [(ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)] :=
    prefix_code_mem (lo := ofs 2 false) (n := len 2 false) (a := r 2 false)
      (c := (bit 3 true ||| (bit 3 false ||| 0))) (xs := [(ofs 3 true,len 3 true), (ofs 3 false,len 3 false)]) (le 2 false) e6
  have e4 : (bit 2 true ||| (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0)))) ∈ allPrefixCodes [(ofs 2 true,len 2 true), (ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)] :=
    prefix_code_mem (lo := ofs 2 true) (n := len 2 true) (a := r 2 true)
      (c := (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0)))) (xs := [(ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)]) (le 2 true) e5
  have e3 : (bit 1 false ||| (bit 2 true ||| (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0))))) ∈ allPrefixCodes [(ofs 1 false,len 1 false), (ofs 2 true,len 2 true), (ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)] :=
    prefix_code_mem (lo := ofs 1 false) (n := len 1 false) (a := r 1 false)
      (c := (bit 2 true ||| (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0))))) (xs := [(ofs 2 true,len 2 true), (ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)]) (le 1 false) e4
  have e2 : (bit 1 true ||| (bit 1 false ||| (bit 2 true ||| (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0)))))) ∈ allPrefixCodes [(ofs 1 true,len 1 true), (ofs 1 false,len 1 false), (ofs 2 true,len 2 true), (ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)] :=
    prefix_code_mem (lo := ofs 1 true) (n := len 1 true) (a := r 1 true)
      (c := (bit 1 false ||| (bit 2 true ||| (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0)))))) (xs := [(ofs 1 false,len 1 false), (ofs 2 true,len 2 true), (ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)]) (le 1 true) e3
  have e1 : (bit 0 false ||| (bit 1 true ||| (bit 1 false ||| (bit 2 true ||| (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0))))))) ∈ allPrefixCodes [(ofs 0 false,len 0 false), (ofs 1 true,len 1 true), (ofs 1 false,len 1 false), (ofs 2 true,len 2 true), (ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)] :=
    prefix_code_mem (lo := ofs 0 false) (n := len 0 false) (a := r 0 false)
      (c := (bit 1 true ||| (bit 1 false ||| (bit 2 true ||| (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0))))))) (xs := [(ofs 1 true,len 1 true), (ofs 1 false,len 1 false), (ofs 2 true,len 2 true), (ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)]) (le 0 false) e2
  have e0 : (bit 0 true ||| (bit 0 false ||| (bit 1 true ||| (bit 1 false ||| (bit 2 true ||| (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0)))))))) ∈ allPrefixCodes [(ofs 0 true,len 0 true), (ofs 0 false,len 0 false), (ofs 1 true,len 1 true), (ofs 1 false,len 1 false), (ofs 2 true,len 2 true), (ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)] :=
    prefix_code_mem (lo := ofs 0 true) (n := len 0 true) (a := r 0 true)
      (c := (bit 0 false ||| (bit 1 true ||| (bit 1 false ||| (bit 2 true ||| (bit 2 false ||| (bit 3 true ||| (bit 3 false ||| 0)))))))) (xs := [(ofs 0 false,len 0 false), (ofs 1 true,len 1 true), (ofs 1 false,len 1 false), (ofs 2 true,len 2 true), (ofs 2 false,len 2 false), (ofs 3 true,len 3 true), (ofs 3 false,len 3 false)]) (le 0 true) e1
  simpa only [bit,ofs,len,Nat.or_zero] using e0

#print axioms encode_nine_seven_marked_two_anchors
end UnionClosedBoundary
