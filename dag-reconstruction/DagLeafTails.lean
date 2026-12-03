import DagDistinctDegreeReconstruction

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagTailIntersections
open DagDegreeSignatures

namespace DagLeafTails
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def Recv (G : Graph n) : Finset (Fin n) := univ\tails G

theorem recv_iff {G : Graph n} (p : Fin n) : p∈Recv G ↔ outdeg G p=0 := by
  simp [Recv]

theorem not_recv_tail {G : Graph n} {p : Fin n} (h : p∉Recv G) : p∈tails G := by
  by_contra e
  exact h (mem_sdiff.mpr ⟨mem_univ _,e⟩)

theorem edge_recv {G : Graph n} (gt : NoTwoStep G) {v p : Fin n}
    (e : G v p=true) : p∈Recv G := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hp
  exact Bool.false_ne_true ((no_incoming_to_tail gt hp v).symm.trans e)

theorem receiver_equiv {G H : Graph (n+1)} (hn : 4≤n) (hd : SameDeck G H)
    (gl : Loopless G) (gt : NoTwoStep G) :
    ∃ e : Recv G≃Recv H,∀ p,headCode H (e p).val=headCode G p.val := by
  classical
  let cg (p : Recv G) := headCode G p.val
  let ch (p : Recv H) := headCode H p.val
  have fibers (X : Graph (n+1)) (z : Fin (n+1)→ℕ) :
      Fintype.card {p : Recv X // headCode X p.val=z} =
        ((Recv X).filter fun p=>headCode X p=z).card := by
    let e : {p : Recv X // headCode X p.val=z} ≃ ((Recv X).filter fun p=>headCode X p=z) :=
      ⟨fun p=>⟨p.val.val,mem_filter.mpr ⟨p.val.prop,p.prop⟩⟩,
        fun p=>⟨⟨p.val,(mem_filter.mp p.prop).1⟩,(mem_filter.mp p.prop).2⟩,
        fun p=>by rfl,fun p=>by rfl⟩
    rw [Fintype.card_congr e,Fintype.card_coe]
  apply colorEquiv cg ch
  intro z
  rw [←Fintype.card_subtype,←Fintype.card_subtype]
  change Fintype.card {p : Recv G // headCode G p.val=z} =
    Fintype.card {p : Recv H // headCode H p.val=z}
  rw [fibers,fibers]
  exact receiver_codes_reconstructible hn hd gl gt z

private def outs (G : Graph n) (v : Fin n) : Finset (Fin n) :=
  univ.filter (fun p=>G v p=true)

private theorem outs_card {G : Graph n} (gl : Loopless G) (v : Fin n) :
    (outs G v).card=outdeg G v := by
  have e : outs G v=(univ.filter (fun p=>p≠v ∧ G v p=true)) := by
    ext p
    unfold outs
    rw [mem_filter,mem_filter]
    simp only [mem_univ,true_and]
    exact ⟨fun e=>⟨fun eq=>Bool.false_ne_true ((gl v).symm.trans (eq ▸ e)),e⟩,And.right⟩
  exact congrArg Finset.card e

theorem exists_target {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    (v : Fin n) (lo : outdeg G v=1) :
    ∃ p : Recv G,∀ q,G v q=true ↔ q=p.val := by
  have one : (outs G v).card=1 := by rw [outs_card gl,lo]
  obtain ⟨p,e⟩ := card_eq_one.mp one
  have pm : p∈outs G v := by rw [e]; simp
  refine ⟨⟨p,edge_recv gt (mem_filter.mp pm).2⟩,fun q=>?_⟩
  change G v q=true ↔ q=p
  have h : G v q=true ↔ q∈outs G v := by simp [outs]
  rw [h,e,mem_singleton]

noncomputable def target {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    (v : Fin n) (lo : outdeg G v=1) : Recv G :=
  Classical.choose (exists_target gl gt v lo)
theorem target_property {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    (v : Fin n) (lo : outdeg G v=1) (q : Fin n) :
    G v q=true ↔ q=(target gl gt v lo).val :=
  Classical.choose_spec (exists_target gl gt v lo) q

def HeavyDistinct (G : Graph n) : Prop :=
  ∀ a b,1<outdeg G a → outdeg G a=outdeg G b → a=b

private theorem presence {G : Graph n} (heavy : HeavyDistinct G)
    {a b : Fin n} (d : 1<outdeg G a) {j : Fin n} (e : outdeg G a=j.val+1) :
    0<headCode G b j ↔ G a b=true := by
  constructor
  · intro hp
    obtain ⟨v,hv⟩ := card_pos.mp hp
    have w := (mem_filter.mp hv).2
    have ne := heavy a v d (e.trans w.2.symm)
    exact ne.symm ▸ w.1
  · intro ab
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ab,e⟩⟩

noncomputable def colorFrom {κ : Type} {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    (lift : Recv G→κ) (v : Fin n) : ℕ⊕(κ⊕κ) :=
  if r : v∈Recv G then .inr (.inr (lift ⟨v,r⟩))
  else if l : outdeg G v=1 then .inr (.inl (lift (target gl gt v l)))
  else .inl (outdeg G v)

def ruleFor {H : Graph n} : (ℕ⊕(Recv H⊕Recv H)) → (ℕ⊕(Recv H⊕Recv H)) → Bool
  | .inl d,.inr (.inr v) => if h : d-1<n then decide (0<headCode H v.val ⟨d-1,h⟩) else false
  | .inr (.inl a), .inr (.inr b) => decide (a=b)
  | _,_=>false

theorem color_rule {G H : Graph (n+1)} (gl : Loopless G) (gt : NoTwoStep G)
    (heavy : HeavyDistinct G) (lift : Recv G→Recv H) (inj : Function.Injective lift)
    (matchCodes : ∀ p,headCode H (lift p).val=headCode G p.val) : ∀ a b,
    G a b=ruleFor (colorFrom gl gt lift a) (colorFrom gl gt lift b) := by
  intro a b
  by_cases ar : a∈Recv G <;> by_cases br : b∈Recv G
  · have f : G a b=false := Bool.eq_false_iff.mpr (fun h=>(mem_sdiff.mp ar).2 (edge_tail gl h))
    simp [colorFrom,ar,br,ruleFor,f]
  · have f := no_incoming_to_tail gt (not_recv_tail br) a
    by_cases al : outdeg G a=1 <;> simp [colorFrom,ar,br,al,ruleFor,f]
  · by_cases al : outdeg G a=1
    · simp only [colorFrom,dif_neg ar,dif_pos al,dif_pos br,ruleFor]
      have cert := target_property gl gt a al b
      have iff : G a b=true ↔ lift (target gl gt a al)=lift ⟨b,br⟩ := by
        rw [cert,inj.eq_iff]
        exact ⟨fun h=>Subtype.ext h.symm,fun h=>(congrArg Subtype.val h).symm⟩
      cases eg : G a b
      · have off : ¬lift (target gl gt a al)=lift ⟨b,br⟩ := fun h=>Bool.false_ne_true (eg.symm.trans (iff.mpr h))
        simp [off]
      · simp [iff.mp eg]
    · have p := tail_mem.mp (not_recv_tail ar)
      have h : 1<outdeg G a := by omega
      have bnd : outdeg G a≤n := indeg_le (transpose G) a
      have dlt : outdeg G a-1<n+1 := by omega
      simp only [colorFrom,dif_neg ar,dif_neg al,dif_pos br,ruleFor,dif_pos dlt,matchCodes]
      let j : Fin (n+1) := ⟨outdeg G a-1,dlt⟩
      have e : outdeg G a=j.val+1 := by dsimp [j]; omega
      have c := presence heavy h e (b:=b)
      by_cases ed : G a b=true
      · simp [ed,c.mpr ed,j]
      · have f : G a b=false := Bool.eq_false_iff.mpr ed
        have w : ¬0<headCode G b j := mt c.mp ed
        simp [f,w,j]
  · have f := no_incoming_to_tail gt (not_recv_tail br) a
    by_cases al : outdeg G a=1 <;> by_cases bl : outdeg G b=1 <;> simp [colorFrom,ar,br,al,bl,ruleFor,f]

private theorem high_iff {κ : Type} {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    (lift : Recv G→κ) (x : Fin n) (d : ℕ) :
    colorFrom gl gt lift x=Sum.inl d ↔ 1<d ∧ outdeg G x=d := by
  by_cases r : x∈Recv G
  · simp [colorFrom,r,(recv_iff x).mp r]; omega
  · by_cases l : outdeg G x=1
    · simp [colorFrom,r,l]; omega
    · simp only [colorFrom,dif_neg r,dif_neg l,Sum.inl.injEq]
      have q := tail_mem.mp (not_recv_tail r)
      exact ⟨fun e=>⟨by omega,e⟩,And.right⟩

private theorem low_iff {κ : Type} {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    (lift : Recv G≃κ) (x : Fin n) (q : κ) :
    colorFrom gl gt lift x=Sum.inr (Sum.inl q) ↔
      outdeg G x=1 ∧ G x (lift.symm q).val=true := by
  by_cases r : x∈Recv G
  · simp [colorFrom,r,(recv_iff x).mp r]
  · by_cases l : outdeg G x=1
    · rw [colorFrom,dif_neg r,dif_pos l]
      simp only [Sum.inr.injEq,Sum.inl.injEq,l,true_and]
      rw [target_property gl gt x l]
      constructor
      · intro h
        have e : target gl gt x l=lift.symm q := lift.injective (h.trans (lift.apply_symm_apply q).symm)
        exact (congrArg Subtype.val e).symm
      · intro h
        have e : target gl gt x l=lift.symm q := Subtype.ext h.symm
        exact (congrArg lift e).trans (lift.apply_symm_apply q)
    · simp [colorFrom,r,l]

private theorem recv_color_iff {κ : Type} {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    (lift : Recv G≃κ) (x : Fin n) (q : κ) :
    colorFrom gl gt lift x=Sum.inr (Sum.inr q) ↔ x=(lift.symm q).val := by
  by_cases r : x∈Recv G
  · simp only [colorFrom,dif_pos r,Sum.inr.injEq]
    constructor
    · intro h
      have e : (⟨x,r⟩ : Recv G)=lift.symm q := lift.injective (h.trans (lift.apply_symm_apply q).symm)
      exact congrArg Subtype.val e
    · intro h
      have e : (⟨x,r⟩ : Recv G)=lift.symm q := Subtype.ext h
      exact (congrArg lift e).trans (lift.apply_symm_apply q)
  · have ne : x≠(lift.symm q).val := fun e=>r (e.symm ▸ (lift.symm q).prop)
    by_cases l : outdeg G x=1 <;> simp [colorFrom,r,l,ne]

theorem color_sizes {G H : Graph (n+1)} (hn : 4≤n) (hd : SameDeck G H)
    (gl : Loopless G) (gt : NoTwoStep G) (hl : Loopless H) (ht : NoTwoStep H)
    (e : Recv G≃Recv H) (matchCodes : ∀ v,headCode H (e v).val=headCode G v.val) :
    ∀ r,(univ.filter (fun v=>colorFrom gl gt e v=r)).card =
      (univ.filter (fun v=>colorFrom hl ht (Equiv.refl (Recv H)) v=r)).card := by
  classical
  rintro (d|(r|r))
  · simp_rw [high_iff]
    by_cases yes : 1<d
    · simp only [yes,true_and]
      exact reconstruct_indeg_profile hn (transpose_deck hd) d
    · simp only [yes,false_and]
  · simp_rw [low_iff]
    let j : Fin (n+1) := ⟨0,by omega⟩
    have p := congrFun (matchCodes (e.symm r)) j
    rw [Equiv.apply_symm_apply] at p
    have eq : (univ.filter (fun v=>outdeg G v=1 ∧ G v (e.symm r).val=true)).card=
        headCode G (e.symm r).val j := by
      unfold headCode
      apply congrArg Finset.card
      ext v
      simp [j,and_comm]
    rw [eq]
    change headCode G (e.symm r).val j=(univ.filter (fun v=>outdeg H v=1 ∧ H v r.val=true)).card
    rw [←p]
    unfold headCode
    apply congrArg Finset.card
    ext v
    simp [j,and_comm]
  · simp_rw [recv_color_iff]
    have one (w : Fin (n+1)) : univ.filter (fun v=>v=w)={w} := by ext v; simp
    rw [one,one,card_singleton,card_singleton]

theorem reconstruct {G H : Graph (n+1)} (hn : 3≤n) (hd : SameDeck G H)
    (gl : Loopless G) (gt : NoTwoStep G) (heavy : HeavyDistinct G) : Iso G H := by
  by_cases small : n=3
  · subst n
    exact reconstruct_noTwoStep_four hd gl gt
  have h4 : 4≤n := by omega
  have hl := loopless_deck (by omega : 0<n) hd gl
  have ht := noTwoStep_deck hn hd gt
  obtain ⟨e,he⟩ := receiver_equiv h4 hd gl gt
  obtain ⟨p,hp⟩ := full_outdegree_equiv h4 hd
  have heavyH : HeavyDistinct H := by
    intro a b ha eq
    have ha' := hp (p.symm a)
    have hb' := hp (p.symm b)
    rw [Equiv.apply_symm_apply] at ha' hb'
    exact p.symm.injective (heavy _ _ (ha' ▸ ha) (ha'.symm.trans (eq.trans hb')))
  exact iso_of_coloring (colorFrom gl gt e) (colorFrom hl ht (Equiv.refl (Recv H))) ruleFor
    (color_rule gl gt heavy e e.injective he)
    (color_rule hl ht heavyH (Equiv.refl (Recv H)) (Equiv.refl _).injective (fun _=>rfl))
    (color_sizes h4 hd gl gt hl ht e he)

theorem reconstruct_dual {G H : Graph (n+1)} (hn : 3≤n) (hd : SameDeck G H)
    (gl : Loopless G) (gt : NoTwoStep G) (heavy : HeavyDistinct (transpose G)) : Iso G H :=
  transpose_iso (reconstruct hn (transpose_deck hd) gl (fun _ _ _ a b=>gt _ _ _ b a) heavy)

#print axioms reconstruct
#print axioms reconstruct_dual
end DagLeafTails
