import CardinalityNineTwoOcticFiveBoard
import CardinalityNineOcticNoMiddleRanks

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

private def fiveTarget (b c : Bool) (i : Fin 3) : Finset (Fin 9) :=
  if i.val = 0 then bitset (xflag b) else
    if i.val = 1 then bitset (yflag b c) else bitset (restFive b c)

set_option maxRecDepth 6000 in
/-- Two octics and no rank-six or rank-seven member on nine points.
A largest quintic forces every other low set either inside it or to meet
three of the four omitted points. The three ways two octic omissions
can meet the quintic give small weighted compatibility certificates. -/
theorem cardinalityWeighted_nine_two_octics_no_six_seven
    (F : Finset (Finset V)) (U A B : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (ha : A ∈ F) (a8 : A.card = 8) (hb : B ∈ F) (b8 : B.card = 8) (ne : A ≠ B)
    (hsub : ∀ C ∈ F, C ⊆ U) (hu : ∀ C ∈ F, ∀ D ∈ F, C ∪ D ∈ F)
    (hmin : ∀ C ∈ F, C.Nonempty → 3 ≤ C.card)
    (no : ∀ C ∈ F, C.card ≤ 5 ∨ 8 ≤ C.card) :
    ∃ i : V, (∑ C ∈ F.filter (fun C => i ∉ C), (C.card + 1)) ≤
      ∑ C ∈ F.filter (fun C => i ∈ C), C.card := by
  classical
  by_cases hD : ∃ D ∈ F, D.card = 5
  swap
  · refine cardinalityWeighted_nine_octic_no_five_six_seven F U A htop hU ha a8 hsub hu hmin ?_
    intro C hC
    rcases no C hC with l|l
    · have e : C.card ≠ 5 := fun f => hD ⟨C,hC,f⟩
      exact Or.inl (by omega)
    · exact Or.inr l
  obtain ⟨D,hD,d5⟩ := hD
  have aS := hsub _ ha
  have bS := hsub _ hb
  have dS := hsub _ hD
  have wA := card_sdiff_of_subset aS
  have wB := card_sdiff_of_subset bS
  rw [hU,a8] at wA
  rw [hU,b8] at wB
  obtain ⟨x,hx⟩ := card_eq_one.mp wA
  obtain ⟨y,hy⟩ := card_eq_one.mp wB
  have xy : x ≠ y := by
    intro j
    apply ne
    calc A = U \ (U \ A) := (Finset.sdiff_sdiff_eq_self aS).symm
      _ = U \ (U \ B) := by rw [hx,hy,j]
      _ = B := Finset.sdiff_sdiff_eq_self bS
  have xU : x ∈ U := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self _)).1
  have yU : y ∈ U := (mem_sdiff.mp (hy.symm ▸ mem_singleton_self _)).1
  let b : Bool := decide (x ∈ D)
  let c : Bool := decide (y ∈ D)
  let C := D \ {x,y}
  let P (i : Fin 3) : Finset V :=
    if i.val = 0 then {x} else if i.val = 1 then {y} else C
  have sP (i : Fin 3) : P i ⊆ U := by
    fin_cases i
    · exact singleton_subset_iff.mpr xU
    · exact singleton_subset_iff.mpr yU
    · exact sdiff_subset.trans dS
  have dex : x ∉ C := by simp [C]
  have dey : y ∉ C := by simp [C]
  have dxC : Disjoint ({x} : Finset V) C := Finset.disjoint_left.mpr
    (fun z hz h => dex (mem_singleton.mp hz ▸ h))
  have dyC : Disjoint ({y} : Finset V) C := Finset.disjoint_left.mpr
    (fun z hz h => dey (mem_singleton.mp hz ▸ h))
  have dxy : Disjoint ({x} : Finset V) {y} := by simpa using xy
  have dP (i j : Fin 3) (hn : i ≠ j) : Disjoint (P i) (P j) := by
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hn rfl) | exact dxy | exact dxC | exact dyC |
      exact dxy.symm | exact dxC.symm | exact dyC.symm
  have dQ : ∀ b c : Bool, ∀ i j : Fin 3, i ≠ j → Disjoint (fiveTarget b c i) (fiveTarget b c j) :=
    by decide +kernel
  let X : Finset V := if b then {x} else ∅
  let Y : Finset V := if c then {y} else ∅
  have eqI : D ∩ {x,y} = X ∪ Y := by
    ext z
    by_cases zx : z = x
    · subst z
      by_cases px : x ∈ D <;> by_cases py : y ∈ D <;> simp [X,Y,b,c,xy,px,py]
    by_cases zy : z = y
    · subst z
      by_cases px : x ∈ D <;> by_cases py : y ∈ D <;> simp [X,Y,b,c,xy.symm,px,py]
    by_cases px : x ∈ D <;> by_cases py : y ∈ D <;> simp [X,Y,b,c,zx,zy,px,py]
  have cu : C.card + (if b then 1 else 0) + (if c then 1 else 0) = 5 := by
    have h := card_sdiff_add_card_inter D ({x,y} : Finset V)
    have d : Disjoint X Y := by unfold X Y; split <;> split <;> simp_all
    rw [d5,eqI,card_union_of_disjoint d] at h
    change C.card + (X.card + Y.card) = 5 at h
    -- Sizes of the two selected singleton pieces.
    have ctX : X.card = if b then 1 else 0 := by unfold X; split <;> simp
    have ctY : Y.card = if c then 1 else 0 := by unfold Y; split <;> simp
    rw [ctX,ctY] at h
    omega
  have targetCard : ∀ b c : Bool, (fiveTarget b c 0).card = 1 ∧ (fiveTarget b c 1).card = 1 ∧
      (fiveTarget b c 2).card + (if b then 1 else 0) + (if c then 1 else 0) = 5 := by decide +kernel
  obtain ⟨tc1,tc2,tc3⟩ := targetCard b c
  have same (i : Fin 3) : (P i).card = (fiveTarget b c i).card := by
    fin_cases i
    · change ({x} : Finset V).card = (fiveTarget b c 0).card
      rw [card_singleton,tc1]
    · change ({y} : Finset V).card = (fiveTarget b c 1).card
      rw [card_singleton,tc2]
    · change C.card = (fiveTarget b c 2).card
      omega
  obtain ⟨enc,lim,rank,surj,join,inj,_,m,cm⟩ :=
    encode_nine_mark_blocks U hU P (fiveTarget b c) sP same dP (dQ b c)
  have label : ∀ b c : Bool,
      bits (fiveTarget b c 0) = xflag b ∧ bits (fiveTarget b c 1) = yflag b c ∧
      bits (fiveTarget b c 2) = restFive b c ∧
      bits ((univ : Finset (Fin 9)) \ fiveTarget b c 0) = (511 ^^^ xflag b) ∧
      bits ((univ : Finset (Fin 9)) \ fiveTarget b c 1) = (511 ^^^ yflag b c) ∧
      (restFive b c ||| (if b then xflag b else 0) ||| (if c then yflag b c else 0)) = 31 :=
    by decide +kernel
  obtain ⟨lx,ly,lc,la,lb,ld⟩ := label b c
  have ea : enc A = (511 ^^^ xflag b) := by
    have h := cm (0 : Fin 3)
    change enc (U \ ({x} : Finset V)) = _ at h
    rw [← hx,Finset.sdiff_sdiff_eq_self aS] at h
    exact h.trans la
  have eb : enc B = (511 ^^^ yflag b c) := by
    have h := cm (1 : Fin 3)
    change enc (U \ ({y} : Finset V)) = _ at h
    rw [← hy,Finset.sdiff_sdiff_eq_self bS] at h
    exact h.trans lb
  have eqD : D = (C ∪ X) ∪ Y := by
    have f := sdiff_union_inter D ({x,y} : Finset V)
    rw [eqI] at f
    simpa only [union_assoc] using f.symm
  have ec : enc C = restFive b c := (m (2 : Fin 3)).trans lc
  have z : enc (∅ : Finset V) = 0 := widthZero _ (lim _) (rank _ (empty_subset _))
  have ex : enc X = if b then xflag b else 0 := by
    unfold X
    split
    · exact (m (0 : Fin 3)).trans lx
    · exact z
  have ey : enc Y = if c then yflag b c else 0 := by
    unfold Y
    split
    · exact (m (1 : Fin 3)).trans ly
    · exact z
  have ed : enc D = 31 := by rw [eqD,join,join,ec,ex,ey,ld]
  have eU : enc U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have known : (twoOcticFiveHigh b c).toFinset ⊆ F.image enc := by
    intro a hma
    have r : a = 31 ∨ a = (511 ^^^ xflag b) ∨ a = (511 ^^^ yflag b c) ∨ a = 511 := by
      simpa [twoOcticFiveHigh] using List.mem_toFinset.mp hma
    rcases r with e|e|e|e
    · rw [e,← ed]; exact mem_image_of_mem enc hD
    · rw [e,← ea]; exact mem_image_of_mem enc ha
    · rw [e,← eb]; exact mem_image_of_mem enc hb
    · rw [e,← eU]; exact mem_image_of_mem enc htop
  refine profileCertificate_sound F U enc hsub hu hmin lim rank surj join inj
    (twoOcticFiveHigh b c) belowSixOrAboveSeven true _ _ ?_ (by simp) known (twoOcticFiveCert b c)
  intro S hs
  rcases no _ hs with h|h <;> simp [belowSixOrAboveSeven,rank _ (hsub _ hs),h]

#print axioms cardinalityWeighted_nine_two_octics_no_six_seven
end UnionClosedBoundary
