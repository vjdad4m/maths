import CardinalityNinePackedMasks

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

theorem packed_core_range : ((List.range 6).map (fun j => packedCoreOrder[j]!)) = packedCoreOrder :=
  by decide +kernel

theorem packed_core_small :
    ∀ (o : Fin 5) (i j : Fin 4), i.val < o.val → j.val < o.val →
      (packedSlot i.val ||| packedSlot j.val) < 2^o.val := by decide +kernel

private theorem singleton_mask_is_flag_for_local_aux : ∀ a ∈ List.range 512, width a = 1 →
    ∃ j ∈ List.range 9, a = packedSlot j := by decide +kernel

private theorem singleton_mask_is_flag_for_local (a : ℕ) (ha : a < 512) (w : width a = 1) :
    ∃ j < 9, a = packedSlot j := by
  obtain ⟨j,hj,e⟩ := singleton_mask_is_flag_for_local_aux a (List.mem_range.mpr ha) w
  exact ⟨j,List.mem_range.mp hj,e⟩

private theorem subset_from_encoding (U : Finset V) (f : Finset V → ℕ)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B)
    (inter : ∀ A B, f (A ∩ B) = f A &&& f B)
    (A B : Finset V) (aU : A ⊆ U) (_bU : B ⊆ U) :
    A ⊆ B ↔ f A &&& f B = f A := by
  constructor
  · intro h
    rw [← inter,inter_eq_left.mpr h]
  · intro h
    rw [← inter] at h
    calc
      A = A ∩ B := (inj _ (inter_subset_left.trans aU) _ aU h).symm
      _ ⊆ B := inter_subset_right

set_option maxHeartbeats 1200000 in
/-- With at most four octic omission marks, extract the exact omitted-pair
graph in the packed notation. The marks' internal graph is a six-bit mask. -/
theorem encode_nine_seven_packed
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (ho : (F.filter (fun A => A.card = 8)).card ≤ 4) :
    ∃ (d : ℕ → ℕ) (r k : ℕ) (f : Finset V → ℕ),
      let o := (F.filter (fun A => A.card = 8)).card
      k < 64 ∧ o + blockPrefix d o + 2*r ≤ 9 ∧
      (sevenPackedEdges o d r k).toFinset.card = (F.filter (fun A => A.card = 7)).card ∧
      (∀ A, f A < 512) ∧ (∀ A ⊆ U, width (f A) = A.card) ∧
      (∀ a < 512, ∃ A ⊆ U, f A = a) ∧
      (∀ A B, f (A ∪ B) = f A ||| f B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B) ∧
      (∀ a, a ∈ sevenPackedHigh o d r k ↔ a ∈ (F.filter (fun A => 7 ≤ A.card)).image f) := by
  classical
  let X := U.filter (fun x => U.erase x ∈ F)
  let E := nineSevenOmissions F U
  let M := sevenOmissionMatching E X
  let o := X.card
  let r := M.card
  have oc := marked_octic_card F U hU hsub
  have o4 : o ≤ 4 := oc.trans_le ho
  have xU : X ⊆ U := filter_subset _ _
  have eInfo (A : Finset V) (hA : A ∈ E) := (mem_nineSevenOmissions F U A).mp hA
  have eSub (A : Finset V) (hA : A ∈ E) : A ⊆ U := (eInfo _ hA).1
  obtain ⟨m,t,d,f,lim,rank,surj,join,inj,inter,cap,_,mark,leaves,matching⟩ :=
    encode_nine_omission_graph_blocks U X E hU xU eSub
      (fun A hA => (eInfo _ hA).2.1) (fun A hA B hB ne => omission_pairs_share_only_marked F U hu A B hA hB ne)
  change o + blockPrefix d o + 2*r ≤ 9 at cap
  have top : f U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have emp : f (∅ : Finset V) = 0 := widthZero _ (lim _) (rank _ (empty_subset _))
  have comp (A : Finset V) (aU : A ⊆ U) : f (U \ A) = 511 ^^^ f A :=
    encoded_nine_complement U A f aU top emp join inter
  let K : Finset (Fin 9) := (nineInterval 0 6).filter (fun j => packedCoreOrder[j.val]! ∈ E.image f)
  let k := bits K
  have klim : k < 64 := by
    have b : k ≤ bits (nineInterval 0 6) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
    exact b.trans_lt (by decide +kernel)
  have core (a : ℕ) : a ∈ packedCore o k ↔ a ∈ packedCoreOrder ∧ a < 2^o ∧ a ∈ E.image f := by
    constructor
    · intro ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      obtain ⟨jr,tt⟩ := List.mem_filter.mp hj
      have j6 : j < 6 := List.mem_range.mp jr
      have jj : j < 9 := by omega
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp tt
      have v : (⟨j,jj⟩ : Fin 9) ∈ bitset k := mem_filter.mpr ⟨mem_univ _,h₁⟩
      rw [show k = bits K from rfl,bitset_bits] at v
      exact ⟨by rw [← packed_core_range]; exact List.mem_map.mpr ⟨j,jr,rfl⟩,
        of_decide_eq_true h₂,(mem_filter.mp v).2⟩
    · rintro ⟨ar,al,ae⟩
      rw [← packed_core_range] at ar
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ar
      have j6 := List.mem_range.mp hj
      let jj : Fin 9 := ⟨j,by omega⟩
      have v : jj ∈ K := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by dsimp [jj]; omega⟩,ae⟩
      have q : jj ∈ bitset k := by rwa [show k = bits K from rfl,bitset_bits]
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,Bool.and_eq_true_iff.mpr
        ⟨(mem_filter.mp q).2,decide_eq_true al⟩⟩,rfl⟩
  have getMark (i : Fin o) : f {(m i).val} = packedSlot i.val :=
    (mark i).trans (packedSlot_info ⟨i.val,by have := i.isLt; omega⟩).2.2
  have leavesU (i : Fin o) : sevenOmissionLeaves E U X (m i).val ⊆ U :=
    (filter_subset _ _).trans sdiff_subset
  have leafCap (i : Fin o) : o + blockPrefix d i.val + d i.val ≤ 9 := by
    rw [Nat.add_assoc,← blockPrefix_succ]
    have q := blockPrefix_mono d (by have := i.isLt; omega : i.val+1≤o)
    omega
  have fLeaf (i : Fin o) (y : V) (hy : y ∈ sevenOmissionLeaves E U X (m i).val) :
      ∃ j < d i.val, f {y} = packedSlot (o+blockPrefix d i.val+j) := by
    have yu := leavesU i hy
    have sc := rank {y} (singleton_subset_iff.mpr yu)
    rw [card_singleton] at sc
    obtain ⟨j,jr,eq⟩ := singleton_mask_is_flag_for_local (f {y}) (lim _) sc
    let I : Fin 9 := ⟨j,jr⟩
    have q := (subset_from_encoding U f inj inter {y} (sevenOmissionLeaves E U X (m i).val)
      (singleton_subset_iff.mpr yu) (leavesU i)).mp (singleton_subset_iff.mpr hy)
    rw [eq,leaves] at q
    obtain ⟨lo,hi⟩ := (packedSlot_mem_interval I (o+blockPrefix d i.val) (d i.val)).mp q
    change o+blockPrefix d i.val ≤ j at lo
    change j < o+blockPrefix d i.val+d i.val at hi
    refine ⟨j-(o+blockPrefix d i.val),by omega,?_⟩
    rw [eq,show o+blockPrefix d i.val+(j-(o+blockPrefix d i.val)) = j by omega]
  have leafPre (i : Fin o) (j : ℕ) (hj : j < d i.val) :
      ∃ y ∈ sevenOmissionLeaves E U X (m i).val, f {y} = packedSlot (o+blockPrefix d i.val+j) := by
    let I : Fin 9 := ⟨o+blockPrefix d i.val+j,by have := leafCap i; omega⟩
    obtain ⟨A,aU,fa⟩ := surj (packedSlot I.val) (packedSlot_info I).1
    have ra := rank A aU
    rw [fa,(packedSlot_info I).2.1] at ra
    obtain ⟨y,rfl⟩ := card_eq_one.mp ra.symm
    have h : packedSlot I.val &&& bits (nineInterval (o+blockPrefix d i.val) (d i.val)) =
        packedSlot I.val := (packedSlot_mem_interval I _ _).mpr ⟨by dsimp [I]; omega,by dsimp [I]; omega⟩
    rw [← fa,← leaves i] at h
    exact ⟨y,singleton_subset_iff.mp ((subset_from_encoding U f inj inter _ _ aU (leavesU i)).mpr h),fa⟩
  have matchCode (i : Fin r) : f (t i).val =
      packedSlot (o+blockPrefix d o+2*i.val) ||| packedSlot (o+blockPrefix d o+2*i.val+1) := by
    rw [matching i]
    change bits (nineInterval (o+blockPrefix d o+2*i.val) 2) = _
    rw [bits_interval_two]
    have h : i.val < M.card := i.isLt
    omega
  have pairCode (x y : V) : f {x,y} = f {x} ||| f {y} := by
    rw [← join]
    congr 1
  have eExact (a : ℕ) : a ∈ sevenPackedEdges o d r k ↔ a ∈ E.image f := by
    constructor
    · intro h
      simp only [sevenPackedEdges,List.mem_append] at h
      rcases h with hc|hs|hm
      · exact (core _).mp hc |>.2.2
      · obtain ⟨i,hi,hs⟩ := List.mem_flatMap.mp hs
        let I : Fin o := ⟨i,List.mem_range.mp hi⟩
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
        obtain ⟨y,hy,fy⟩ := leafPre I j (List.mem_range.mp hj)
        exact mem_image.mpr ⟨{(m I).val,y},(mem_filter.mp hy).2,by rw [pairCode,getMark,fy]⟩
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
        let I : Fin r := ⟨i,List.mem_range.mp hi⟩
        exact mem_image.mpr ⟨(t I).val,(mem_filter.mp (t I).property).1,matchCode I⟩
    · intro h
      obtain ⟨A,ae,rfl⟩ := mem_image.mp h
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (eInfo _ ae).2.1
      classical
      have aux (x y : V) (ae : ({x,y} : Finset V) ∈ E) (xX : x ∈ X) (ny : y ∉ X) :
          f {x,y} ∈ packedSpokes o d := by
        obtain ⟨i,ix⟩ := m.surjective ⟨x,xX⟩
        have ix' : (m i).val = x := congrArg Subtype.val ix
        have yL : y ∈ sevenOmissionLeaves E U X (m i).val :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨eSub _ ae (by simp),ny⟩,ix'.symm ▸ ae⟩
        obtain ⟨j,jr,yc⟩ := fLeaf i y yL
        apply List.mem_flatMap.mpr
        refine ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨j,List.mem_range.mpr jr,?_⟩⟩
        rw [pairCode,← ix',getMark,yc]
      simp only [sevenPackedEdges,List.mem_append]
      by_cases xX : x ∈ X <;> by_cases yX : y ∈ X
      · left
        apply (core _).mpr
        obtain ⟨i,ix⟩ := m.surjective ⟨x,xX⟩
        obtain ⟨j,jy⟩ := m.surjective ⟨y,yX⟩
        have x' : (m i).val = x := congrArg Subtype.val ix
        have y' : (m j).val = y := congrArg Subtype.val jy
        let ii : Fin 4 := ⟨i.val,i.isLt.trans_le o4⟩
        let jj : Fin 4 := ⟨j.val,j.isLt.trans_le o4⟩
        have nne : ii ≠ jj := by
          intro h
          have w : i = j := Fin.ext (congrArg (fun q : Fin 4 => q.val) h)
          exact ne (x'.symm.trans (by rwa [w]))
        have hcode : f {x,y} = packedSlot ii.val ||| packedSlot jj.val := by
          rw [pairCode,← x',← y',getMark,getMark]
        refine ⟨hcode ▸ ?_,?_,mem_image_of_mem f ae⟩
        · exact packed_core_two ii jj nne
        · rw [hcode]
          exact packed_core_small ⟨o,by omega⟩ ii jj i.isLt j.isLt
      · exact Or.inr (Or.inl (aux x y ae xX yX))
      · have f' : ({x,y} : Finset V) = {y,x} := by ext a; simp [or_comm]
        rw [f']
        exact Or.inr (Or.inl (aux y x (f' ▸ ae) yX xX))
      · have hm : ({x,y} : Finset V) ∈ M := mem_filter.mpr ⟨ae,by simp [Finset.disjoint_left,xX,yX]⟩
        obtain ⟨i,iq⟩ := t.surjective ⟨_,hm⟩
        right
        right
        apply List.mem_map.mpr
        refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
        exact (matchCode i).symm.trans (congrArg (f ∘ Subtype.val) iq)
  have cardE : (sevenPackedEdges o d r k).toFinset.card = (F.filter (fun A => A.card = 7)).card := by
    have hel : (sevenPackedEdges o d r k).toFinset = E.image f := by
      ext a
      exact List.mem_toFinset.trans (eExact a)
    rw [hel,card_image_of_injOn (fun _ a _ b eq => inj _ (eSub _ a) _ (eSub _ b) eq)]
    exact nineSevenOmissions_card F U hU hsub
  have high (a : ℕ) : a ∈ sevenPackedHigh o d r k ↔
      a ∈ (F.filter (fun A => 7 ≤ A.card)).image f := by
    constructor
    · intro h
      simp only [sevenPackedHigh,List.mem_cons,List.mem_append] at h
      rcases h with rfl|h|h
      · rw [← top]; exact mem_image_of_mem f (mem_filter.mpr ⟨htop,by omega⟩)
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        let I : Fin o := ⟨i,List.mem_range.mp hi⟩
        let x := (m I).val
        obtain ⟨xu,xe⟩ := mem_filter.mp (m I).property
        have s : U \ {x} = U.erase x := by ext y; simp [and_comm]
        have eq := comp {x} (singleton_subset_iff.mpr xu)
        rw [s,getMark] at eq
        rw [← eq]
        exact mem_image_of_mem f (mem_filter.mpr ⟨xe,by rw [card_erase_of_mem xu,hU]; decide⟩)
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        obtain ⟨A,ae,rfl⟩ := mem_image.mp ((eExact p).mp hp)
        obtain ⟨aU,a2,af⟩ := eInfo _ ae
        rw [← comp A aU]
        exact mem_image_of_mem f (mem_filter.mpr ⟨af,by rw [card_sdiff_of_subset aU,hU,a2]⟩)
    · intro h
      obtain ⟨A,hA,rfl⟩ := mem_image.mp h
      obtain ⟨Af,a7⟩ := mem_filter.mp hA
      have aU := hsub _ Af
      have up := (card_le_card aU).trans_eq hU
      simp only [sevenPackedHigh,List.mem_cons,List.mem_append]
      rcases (show A.card = 7 ∨ A.card = 8 ∨ A.card = 9 by omega) with eq|eq|eq
      · right
        right
        let B := U \ A
        have bu : B ⊆ U := sdiff_subset
        have bE : B ∈ E := (mem_nineSevenOmissions F U _).mpr
          ⟨bu,by rw [card_sdiff_of_subset aU,hU,eq],by rwa [show U \ B = A from Finset.sdiff_sdiff_eq_self aU]⟩
        exact List.mem_map.mpr ⟨f B,(eExact _).mpr (mem_image_of_mem f bE),
          (comp B bu).symm.trans (congrArg f (Finset.sdiff_sdiff_eq_self aU))⟩
      · right
        left
        have aa : (U \ A).card = 1 := by rw [card_sdiff_of_subset aU,hU,eq]
        obtain ⟨x,xx⟩ := card_eq_one.mp aa
        have xu : x ∈ U := sdiff_subset (xx.symm ▸ mem_singleton_self x)
        have s : U.erase x = U \ {x} := by ext y; simp [and_comm]
        have fA : U.erase x = A := by rw [s,← xx,Finset.sdiff_sdiff_eq_self aU]
        obtain ⟨i,im⟩ := m.surjective ⟨x,mem_filter.mpr ⟨xu,fA.symm ▸ Af⟩⟩
        have ix : (m i).val = x := congrArg Subtype.val im
        refine List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
        have er := comp {x} (singleton_subset_iff.mpr xu)
        rw [← s,fA,← ix,getMark] at er
        exact er.symm
      · left
        exact widthTop _ (lim _) ((rank _ aU).trans eq)
  exact ⟨d,r,k,f,klim,oc ▸ cap,oc ▸ cardE,lim,rank,surj,join,inj,oc ▸ high⟩

#print axioms encode_nine_seven_packed
end UnionClosedBoundary
