import CardinalityOmissionCoreStructure
import CardinalityNineAlternatingBlocks
import CardinalityNinePackedKey

namespace UnionClosedBoundary.NineMask
open Finset

abbrev OmissionShape := List (ℕ × ℕ)

def shapeCode (p : ℕ × ℕ) : ℕ := 10*p.1+p.2
def shapeSize (s : OmissionShape) := (s.map (fun z => z.1+z.2)).sum
def shapeOffset (s : OmissionShape) (i : ℕ) :=
  blockPrefix (fun j => (s[j]!).1+(s[j]!).2) i
def shapeCoreMask (s : OmissionShape) (i : ℕ) := (2^(s[i]!).1-1) <<< shapeOffset s i
def shapeLeafMask (s : OmissionShape) (i : ℕ) := (2^(s[i]!).2-1) <<< (shapeOffset s i+(s[i]!).1)

def shapeOctics (s : OmissionShape) : List ℕ :=
  ((List.range s.length).filter (fun i => (s[i]!).1==1)).map (fun i => 511 ^^^ shapeCoreMask s i)

def shapeHigh (s : OmissionShape) : List ℕ := 511 :: shapeOctics s

def shapeAllows (s : OmissionShape) (a : ℕ) : Bool :=
  let b := 511 ^^^ a
  (List.range s.length).all fun i =>
    ((shapeCoreMask s i ||| shapeLeafMask s i) &&& b == 0) ||
       (shapeCoreMask s i &&& b == shapeCoreMask s i)

structure OmissionShapeEncoding {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V) where
  shape : OmissionShape
  size : shapeSize shape = 9
  pos : ∀ p ∈ shape, 1 ≤ p.1
  order : shape.Pairwise (fun a b => shapeCode a ≤ shapeCode b)
  f : Finset V → ℕ
  bound : ∀ A, f A < 512
  rank : ∀ A ⊆ U, width (f A) = A.card
  surj : ∀ a < 512, ∃ A ⊆ U, f A = a
  join : ∀ A B, f (A ∪ B) = f A ||| f B
  inj : ∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B
  allowed : ∀ A ∈ F, shapeAllows shape (f A) = true
  octic : ∀ a, a ∈ shapeOctics shape ↔ a ∈ (F.filter (fun A => A.card = 8)).image f
  known : (shapeHigh shape).toFinset ⊆ F.image f
  octicCount : (shape.filter (fun p => p.1==1)).length =
    (F.filter (fun A => A.card = 8)).card

set_option maxHeartbeats 1000000 in
/-- Minimal omission classes give an ordered, exact nine-point profile.
The only allowed omissions inside a block either are empty or contain its
whole core. Every coatom is recovered exactly from a singleton core. -/
theorem encode_nine_omission_shape {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    Nonempty (OmissionShapeEncoding F U) := by
  classical
  obtain ⟨R,hR,hDis,hCover,hForced⟩ := omissionCore_regions F U
  let B := omissionCores F U
  let profile (A : Finset V) := (A.card,(R A \ A).card)
  let le (a b : Finset V) := decide (shapeCode (profile a) ≤ shapeCode (profile b))
  let W := B.toList.mergeSort le
  have wp : W.Perm B.toList := List.mergeSort_perm _ _
  have wa (A : Finset V) : A ∈ W ↔ A ∈ B := wp.mem_iff.trans mem_toList
  have nd : W.Nodup := wp.nodup_iff.mpr (Finset.nodup_toList _)
  have sorted : W.Pairwise (fun A B => shapeCode (profile A) ≤ shapeCode (profile B)) := by
    have e := List.pairwise_mergeSort (le := le)
      (fun A B C ab bc => decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc)))
      (fun A B => by rcases le_total (shapeCode (profile A)) (shapeCode (profile B)) with e|e <;> simp [le,e])
      B.toList
    simpa only [le,decide_eq_true_eq] using e
  let A (i : Fin W.length) : Finset V := W[i.val]
  let L (i : Fin W.length) : Finset V := R (A i) \ A i
  have aB (i : Fin W.length) : A i ∈ B := (wa _).mp (List.getElem_mem i.isLt)
  have aSur (C : Finset V) (cB : C ∈ B) : ∃ i : Fin W.length, A i = C := by
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp ((wa C).mpr cB)
    exact ⟨⟨j,hj⟩,e⟩
  have aInj : Function.Injective A := List.nodup_iff_injective_getElem.mp nd
  have aU (i : Fin W.length) : A i ⊆ U := ((hR _ (aB i)).1).trans (hR _ (aB i)).2
  have lU (i : Fin W.length) : L i ⊆ U := sdiff_subset.trans (hR _ (aB i)).2
  have aR (i : Fin W.length) : A i ⊆ R (A i) := (hR _ (aB i)).1
  have dR (i j : Fin W.length) (diff : i ≠ j) : Disjoint (R (A i)) (R (A j)) :=
    hDis _ (aB _) _ (aB _) (fun e => diff (aInj e))
  have aa (i j : Fin W.length) (diff : i ≠ j) : Disjoint (A i) (A j) :=
    (dR _ _ diff).mono (aR _) (aR _)
  have ll (i j : Fin W.length) (diff : i ≠ j) : Disjoint (L i) (L j) :=
    (dR _ _ diff).mono sdiff_subset sdiff_subset
  have al (i j : Fin W.length) : Disjoint (A i) (L j) := by
    by_cases h : i = j
    · subst j
      exact Finset.disjoint_left.mpr (fun x hx hl => (mem_sdiff.mp hl).2 hx)
    · exact (dR _ _ h).mono (aR _) sdiff_subset
  let s := W.map profile
  have ls : s.length = W.length := List.length_map _
  have sget (i : ℕ) (hi : i<W.length) : s[i]! = profile (A ⟨i,hi⟩) := by
    have e : i<s.length := ls.symm ▸ hi
    rw [getElem!_pos s i e]
    simp [s,A]
  let c (i : ℕ) := (s[i]!).1
  let l (i : ℕ) := (s[i]!).2
  have cSz (i : Fin W.length) : c i.val = (A i).card := congrArg Prod.fst (sget _ i.isLt)
  have lSz (i : Fin W.length) : l i.val = (L i).card := congrArg Prod.snd (sget _ i.isLt)
  obtain ⟨_,f,lim,rank,surj,join,inj,inter,coreMask,leafMask⟩ :=
    encode_nine_alternating_blocks U hU A L c l cSz lSz aU lU aa ll al
  have region (i : Fin W.length) : A i ∪ L i = R (A i) := by
    rw [union_comm]
    exact sdiff_union_of_subset (aR _)
  have cover : (univ : Finset (Fin W.length)).biUnion (fun i => R (A i)) = U := by
    ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,_,xr⟩
      exact (hR _ (aB _)).2 xr
    · intro xu
      obtain ⟨C,cB,xr⟩ := hCover x xu
      obtain ⟨i,ei⟩ := aSur C cB
      exact ⟨i,mem_univ _,ei.symm ▸ xr⟩
  have size : shapeSize s = 9 := by
    have eq := card_biUnion (s := (univ : Finset (Fin W.length))) (t := fun i => R (A i))
      (fun i _ j _ hij => dR i j hij)
    rw [cover,hU] at eq
    have sum : (∑ j ∈ range W.length, (c j+l j)) = ∑ i : Fin W.length, (R (A i)).card := by
      refine sum_bij (fun j hj => (⟨j,mem_range.mp hj⟩ : Fin W.length))
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h) ?_ ?_
      · intro i _
        exact ⟨i.val,mem_range.mpr i.isLt,Fin.ext rfl⟩
      · intro i hi
        let I : Fin W.length := ⟨i,mem_range.mp hi⟩
        have h := card_union_of_disjoint (al I I)
        rw [region,← cSz I,← lSz I] at h
        exact h.symm
    rw [← sum] at eq
    have e : degreePrefix (fun i => c i+l i) W.length = s.map (fun z => z.1+z.2) := by
      apply List.ext_getElem
      · simp [ls,degreePrefix]
      · intro i hi hj
        have ih : i<W.length := by simpa [degreePrefix] using hi
        have jh : i<s.length := by rwa [ls]
        rw [List.getElem_map]
        change (degreePrefix (fun i => c i+l i) W.length)[i] = (s[i]).1+(s[i]).2
        have u := packedDegree_prefix (fun i => c i+l i) W.length i ih
        unfold packedDegree at u
        rw [getElem!_pos (degreePrefix (fun i => c i+l i) W.length) i hi] at u
        simpa only [c,l,getElem!_pos s i jh] using u
    unfold shapeSize
    rw [← e,degreePrefix_sum]
    exact eq.symm
  have top : f U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have emp : f (∅ : Finset V) = 0 := widthZero _ (lim _) (rank _ (empty_subset _))
  have cmp (P : Finset V) (pU : P ⊆ U) : f (U \ P) = 511 ^^^ f P :=
    encoded_nine_complement U P f pU top emp join inter
  have allow (P : Finset V) (pF : P ∈ F) : shapeAllows s (f P) = true := by
    unfold shapeAllows
    apply List.all_eq_true.mpr
    intro i im
    let I : Fin W.length := ⟨i,ls ▸ List.mem_range.mp im⟩
    have aCode : f (A I) = shapeCoreMask s i := coreMask I
    have lCode : f (L I) = shapeLeafMask s i := leafMask I
    have rCode : f (R (A I)) = shapeCoreMask s i ||| shapeLeafMask s i := by
      rw [← region I,join,aCode,lCode]
    rw [← cmp _ (hsub _ pF),← rCode,← inter,← aCode,← inter]
    by_cases h : (R (A I) ∩ (U \ P)).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨xr,xp⟩ := mem_inter.mp hx
      have d := hForced _ (aB I) x xr P pF (mem_sdiff.mp xp).2
      have sub : A I ⊆ U \ P := fun y ya => mem_sdiff.mpr
        ⟨aU I ya,fun hp => Finset.disjoint_left.mp d ya hp⟩
      rw [inter_eq_left.mpr sub]
      simp
    · rw [not_nonempty_iff_eq_empty.mp h,emp]
      rfl
  have cMask (i : Fin W.length) : f (A i) = shapeCoreMask s i.val := coreMask i
  have octics (a : ℕ) : a ∈ shapeOctics s ↔ a ∈ (F.filter (fun A => A.card = 8)).image f := by
    constructor
    · intro hh
      obtain ⟨i,im,rfl⟩ := List.mem_map.mp hh
      obtain ⟨ir,r1⟩ := List.mem_filter.mp im
      let I : Fin W.length := ⟨i,ls ▸ List.mem_range.mp ir⟩
      have k1 : (A I).card = 1 := (cSz I).symm.trans (beq_iff_eq.mp r1)
      obtain ⟨x,ex⟩ := card_eq_one.mp k1
      have xu := aU I (ex.symm ▸ mem_singleton_self x)
      have n : (U.erase x).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem xu,hU]
        decide
      have af : U.erase x ∈ F := (omissionCore_singleton_iff F U x xu n hsub hu).mp (ex ▸ aB I)
      have u : U.erase x = U \ A I := by rw [ex]; ext y; simp [and_comm]
      have e := cmp (A I) (aU I)
      rw [← u,cMask I] at e
      rw [← e]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨af,by rw [card_erase_of_mem xu,hU]⟩)
    · intro ha
      obtain ⟨P,pF,rfl⟩ := mem_image.mp ha
      obtain ⟨pf,p8⟩ := mem_filter.mp pF
      have ps := hsub _ pf
      have e : (U \ P).card = 1 := by rw [card_sdiff_of_subset ps,hU,p8]
      obtain ⟨x,xE⟩ := card_eq_one.mp e
      have xu : x ∈ U := sdiff_subset (xE.symm ▸ mem_singleton_self x)
      have n : (U.erase x).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem xu,hU]
        decide
      have u : U.erase x = P := by
        have eq : U.erase x = U \ {x} := by ext y; simp [and_comm]
        rw [eq,← xE,Finset.sdiff_sdiff_eq_self ps]
      obtain ⟨i,ri⟩ := aSur {x} ((omissionCore_singleton_iff F U x xu n hsub hu).mpr (u.symm ▸ pf))
      refine List.mem_map.mpr ⟨i.val,List.mem_filter.mpr ⟨List.mem_range.mpr (ls.symm ▸ i.isLt),?_⟩,?_⟩
      · have w := cSz i
        rw [ri,card_singleton] at w
        exact beq_iff_eq.mpr w
      · rw [← cMask i,← cmp _ (aU i),ri,← xE,Finset.sdiff_sdiff_eq_self ps]
  have count : (s.filter (fun p => p.1==1)).length = (F.filter (fun A => A.card = 8)).card := by
    let E := W.filter (fun A => A.card==1)
    have e : (s.filter (fun p => p.1==1)).length = E.length := by
      rw [List.filter_map,List.length_map]
      rfl
    rw [e]
    have q : E.toFinset.image (fun C => U \ C) = F.filter (fun A => A.card = 8) := by
      ext P
      constructor
      · intro hp
        obtain ⟨C,cE,rfl⟩ := mem_image.mp hp
        obtain ⟨cW,c1⟩ := List.mem_filter.mp (List.mem_toFinset.mp cE)
        obtain ⟨x,d⟩ := card_eq_one.mp (beq_iff_eq.mp c1)
        have xu := (omissionCore_characterization F U C ((wa C).mp cW)).2.1 (d.symm ▸ mem_singleton_self _)
        have n : (U.erase x).Nonempty := by apply card_pos.mp; rw [card_erase_of_mem xu,hU]; decide
        have fr := (omissionCore_singleton_iff F U x xu n hsub hu).mp (d ▸ (wa C).mp cW)
        have ie : U \ C = U.erase x := by rw [d]; ext y; simp [and_comm]
        exact mem_filter.mpr ⟨ie.symm ▸ fr,by rw [ie,card_erase_of_mem xu,hU]⟩
      · intro hp
        obtain ⟨pf,p8⟩ := mem_filter.mp hp
        have ps := hsub _ pf
        have e : (U \ P).card = 1 := by rw [card_sdiff_of_subset ps,hU,p8]
        obtain ⟨x,xE⟩ := card_eq_one.mp e
        have xu : x ∈ U := sdiff_subset (xE.symm ▸ mem_singleton_self x)
        have n : (U.erase x).Nonempty := by apply card_pos.mp; rw [card_erase_of_mem xu,hU]; decide
        have u : U.erase x = P := by
          have eq : U.erase x = U \ {x} := by ext y; simp [and_comm]
          rw [eq,← xE,Finset.sdiff_sdiff_eq_self ps]
        have cc := (omissionCore_singleton_iff F U x xu n hsub hu).mpr (u.symm ▸ pf)
        exact mem_image.mpr ⟨U \ P,List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(wa _).mpr (xE.symm ▸ cc),beq_iff_eq.mpr e⟩),Finset.sdiff_sdiff_eq_self ps⟩
    rw [← q]
    have inj : Set.InjOn (fun C => U \ C) ↑E.toFinset := by
      intro C hC D hD he
      have h₁ := (omissionCore_characterization F U C ((wa C).mp (List.mem_filter.mp
        (List.mem_toFinset.mp hC)).1)).2.1
      have h₂ := (omissionCore_characterization F U D ((wa D).mp (List.mem_filter.mp
        (List.mem_toFinset.mp hD)).1)).2.1
      have w := congrArg (U \ ·) he
      rwa [Finset.sdiff_sdiff_eq_self h₁,Finset.sdiff_sdiff_eq_self h₂] at w
    rw [card_image_of_injOn inj,List.toFinset_card_of_nodup (nd.filter _)]
  have pos : ∀ p ∈ s, 1 ≤ p.1 := by
    intro p h
    obtain ⟨C,cw,rfl⟩ := List.mem_map.mp h
    exact card_pos.mpr (omissionCore_characterization F U C ((wa C).mp cw)).1
  have order : s.Pairwise (fun a b => shapeCode a ≤ shapeCode b) := by
    simpa only [s,List.pairwise_map] using sorted
  refine ⟨⟨s,size,pos,order,f,lim,rank,surj,join,inj,allow,octics,?_,count⟩⟩
  intro a ha
  rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with e|aH
  · rw [e,← top]
    exact mem_image_of_mem _ htop
  · obtain ⟨Q,hQ,rfl⟩ := mem_image.mp ((octics _).mp aH)
    exact mem_image_of_mem _ (mem_filter.mp hQ).1

#print axioms encode_nine_omission_shape
end UnionClosedBoundary.NineMask
