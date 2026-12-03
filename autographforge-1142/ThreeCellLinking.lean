import BridgeShoreSplit

/-! A three-cell quotient with two internal connections and one exit. -/
namespace CubicAttachment.ThreeCell
open Finset SimpleGraph CubicLocalCut BridgeShore
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def links (B C : Finset V) : Finset (V × V) := (B ×ˢ C).filter (fun x => G.Adj x.1 x.2)

theorem mem_links {B C : Finset V} {x y : V} :
    (x,y)∈links G B C ↔ x∈B ∧ y∈C ∧ G.Adj x y := by
  simp only [links,mem_filter,mem_product, and_assoc]

abbrev nlinks (B C : Finset V) : ℕ := (links G B C).card

theorem nlinks_symm (B C : Finset V) : nlinks G C B=nlinks G B C := by
  have H : links G C B=(links G B C).map (Equiv.prodComm V V).toEmbedding := by
    ext z
    obtain ⟨x,y⟩ := z
    rw [mem_links]
    constructor
    · rintro ⟨hx,hy,adj⟩
      exact mem_map.mpr ⟨(y,x),(mem_links G).mpr ⟨hy,hx,adj.symm⟩,rfl⟩
    · intro h
      obtain ⟨⟨a,b⟩,hm,eq⟩ := mem_map.mp h
      change (b,a)=(x,y) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨h1,h2,adj⟩ := (mem_links G).mp hm
      exact ⟨h2,h1,adj.symm⟩
  change (links G C B).card=(links G B C).card
  rw [H,card_map]

theorem nlinks_union_right (B C D : Finset V) (cd : Disjoint C D) :
    nlinks G B (C∪D)=nlinks G B C+nlinks G B D := by
  have E : links G B (C∪D)=links G B C∪links G B D := by
    ext z
    obtain ⟨x,y⟩ := z
    simp only [mem_union, mem_links]
    tauto
  have dis : Disjoint (links G B C) (links G B D) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h h'
    exact (Finset.disjoint_left.mp cd) ((mem_links G).mp h).2.1 ((mem_links G).mp h').2.1
  change (links G B (C∪D)).card=(links G B C).card+(links G B D).card
  rw [E,card_union_of_disjoint dis]

theorem crossing_nlinks (B : Finset V) :
    crossing G B=nlinks G B (univ\B) := by
  rw [←BridgeShore.exit_count]
  congr 1
  ext z
  obtain ⟨x,y⟩ := z
  simp [mem_exitPairs,mem_links]

theorem nlinks_eq_one_iff (B C : Finset V) :
    nlinks G B C=1 ↔
      ∃ x∈B,∃ y∈C,G.Adj x y ∧ (∀ x'∈B,∀ y'∈C,G.Adj x' y'→x'=x ∧ y'=y) := by
  constructor
  · intro one
    obtain ⟨⟨x,y⟩,h⟩ := card_eq_one.mp one
    have e : (x,y) ∈ links G B C := by rw [h]; exact mem_singleton_self _
    obtain ⟨hx,hy,adj⟩ := (mem_links G).mp e
    refine ⟨x,hx,y,hy,adj,fun x' hx' y' hy' adj' =>?_⟩
    have e' := (mem_links G).mpr ⟨hx',hy',adj'⟩
    rw [h] at e'
    exact Prod.mk.inj (mem_singleton.mp e')
  · rintro ⟨x,hx,y,hy,adj,only⟩
    apply card_eq_one.mpr
    refine ⟨(x,y),?_⟩
    ext z
    obtain ⟨a,b⟩ := z
    rw [mem_links,mem_singleton,Prod.mk.injEq]
    exact ⟨fun ⟨ha,hb,e⟩=>only a ha b hb e,fun ⟨rfl,rfl⟩=>⟨hx,hy,adj⟩⟩

theorem nlinks_eq_zero_iff (B C : Finset V) :
    nlinks G B C=0 ↔ ∀ x∈B,∀ y∈C,¬G.Adj x y := by
  change (links G B C).card=0 ↔ _
  rw [card_eq_zero]
  constructor
  · intro h x hx y hy e
    have H := (mem_links G).mpr ⟨hx,hy,e⟩
    rw [h] at H
    exact notMem_empty _ H
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ hy
    obtain ⟨h1,h2,adj⟩ := (mem_links G).mp hy
    exact h x h1 y h2 adj

/-- A connected ambient induced region must have an edge across each proper internal cut. -/
theorem nlinks_pos_on_cut {A B : Finset V} (sub : B⊆A)
    (inside : B.Nonempty) (outside : (A\B).Nonempty) (conn : (G.induce (A : Set V)).Connected) :
    0<nlinks G B (A\B) := by
  by_contra! notpos
  have closed := (nlinks_eq_zero_iff G B (A\B)).mp (by omega)
  obtain ⟨x,xB⟩ := inside
  obtain ⟨y,yDiff⟩ := outside
  let x' : (A : Set V) := ⟨x,sub xB⟩
  let y' : (A : Set V) := ⟨y,(mem_sdiff.mp yDiff).1⟩
  have stay {a b : (A : Set V)} (p : (G.induce (A : Set V)).Walk a b)
      (ha : a.val∈B) : b.val∈B := by
    induction p with
    | nil => exact ha
    | @cons u v w e _ ih =>
      apply ih
      by_contra hv
      exact closed u.val ha v.val (mem_sdiff.mpr ⟨v.prop,hv⟩) e
  exact (mem_sdiff.mp yDiff).2 (stay (conn x' y').some xB)

private theorem sdiff_cell {A B C D : Finset V} (part : A=B∪C∪D)
    (bc : Disjoint B C) (bd : Disjoint B D) : A\B=C∪D := by
  ext x
  simp only [mem_sdiff,part,mem_union]
  have s : x∈B→x∈C→False := fun h j => Finset.disjoint_left.mp bc h j
  have t : x∈B→x∈D→False := fun h j => Finset.disjoint_left.mp bd h j
  tauto

private theorem outside_cell {A B C D : Finset V} (part : A=B∪C∪D)
    (bc : Disjoint B C) (bd : Disjoint B D) :
    (univ : Finset V)\B=(C∪D)∪(univ\A) := by
  ext x
  simp only [mem_sdiff,part,mem_univ,true_and,mem_union]
  have s : x∈B→x∈C→False := fun h j => Finset.disjoint_left.mp bc h j
  have t : x∈B→x∈D→False := fun h j => Finset.disjoint_left.mp bd h j
  tauto

private theorem port_counts {A B C D : Finset V} (part : A=B∪C∪D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) :
    crossing G B=nlinks G B C+nlinks G B D+nlinks G B (univ\A) := by
  rw [crossing_nlinks G B,outside_cell part bc bd]
  have dis : Disjoint (C∪D) (univ\A) := by
    rw [Finset.disjoint_left]
    intro x h w
    apply (mem_sdiff.mp w).2
    rw [part]
    rcases mem_union.mp h with hc|hd
    · exact mem_union_left _ (mem_union_right _ hc)
    · exact mem_union_right _ hd
  rw [nlinks_union_right G _ _ _ dis,nlinks_union_right G _ _ _ cd]

private theorem port_outer {A B C D : Finset V} (part : A=B∪C∪D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) :
    crossing G A=nlinks G B (univ\A)+nlinks G C (univ\A)+nlinks G D (univ\A) := by
  rw [crossing_nlinks,←nlinks_symm G A _,part]
  rw [nlinks_union_right G _ _ _ (Finset.disjoint_union_left.mpr ⟨bd,cd⟩)]
  rw [nlinks_union_right G _ _ _ bc]
  rw [nlinks_symm G _ B,nlinks_symm G _ C,nlinks_symm G _ D]

/-- Ordered cells with exits 1-2-2 are a path rooted at a two-exit endpoint.
Those with exits 1-1-3 are rooted at the three-exit cell, which joins both leaves. -/
theorem links_classification {A B C D : Finset V} (part : A=B∪C∪D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D)
    (bn : B.Nonempty) (cn : C.Nonempty) (dn : D.Nonempty)
    (conn : (G.induce (A : Set V)).Connected) (one : crossing G A=1)
    (b1 : crossing G B=1)
    (pattern : (crossing G C=2 ∧ crossing G D=2) ∨ (crossing G C=1 ∧ crossing G D=3)) :
    let O : Finset V := univ\A
    ((crossing G C=2 ∧ crossing G D=2) ∧
      ((nlinks G B C=1 ∧ nlinks G B D=0 ∧ nlinks G C D=1 ∧ nlinks G D O=1) ∨
       (nlinks G B C=0 ∧ nlinks G B D=1 ∧ nlinks G C D=1 ∧ nlinks G C O=1))) ∨
    ((crossing G C=1 ∧ crossing G D=3) ∧
      (nlinks G B C=0 ∧ nlinks G B D=1 ∧ nlinks G C D=1 ∧ nlinks G D O=1)) := by
  have partC : A=C∪B∪D := by rw [part,union_comm B C]
  have partD : A=D∪B∪C := by rw [part]; ac_rfl
  have wB := port_counts G part bc bd cd
  have wC := port_counts G partC bc.symm cd bd
  have wD := port_counts G partD bd.symm cd.symm bc
  have wO := port_outer G part bc bd cd
  have cuts {X Y Z : Finset V} (h : A=X∪Y∪Z) (xy : Disjoint X Y) (xz : Disjoint X Z)
      (yz : Disjoint Y Z) (xp : X.Nonempty) (yp : Y.Nonempty) :
      0<nlinks G X Y+nlinks G X Z := by
    have sub : X⊆A := by intro x k; rw [h]; exact mem_union_left _ (mem_union_left _ k)
    have e := sdiff_cell h xy xz
    have diff : (A\X).Nonempty := by rw [e]; exact yp.mono (subset_union_left : Y⊆Y∪Z)
    have P := nlinks_pos_on_cut G sub xp diff conn
    rwa [e,nlinks_union_right G _ _ _ yz] at P
  have pB := cuts part bc bd cd bn cn
  have pC := cuts partC bc.symm cd bd cn bn
  have pD := cuts partD bd.symm cd.symm bc dn bn
  rw [nlinks_symm G B C] at wC pC
  rw [nlinks_symm G B D,nlinks_symm G C D] at wD pD
  rcases pattern with pat|pat
  · left
    refine ⟨pat,?_⟩
    rcases pat with ⟨c2,d2⟩
    omega
  · right
    refine ⟨pat,?_⟩
    rcases pat with ⟨c1,d3⟩
    omega

#print axioms links_classification
end CubicAttachment.ThreeCell
