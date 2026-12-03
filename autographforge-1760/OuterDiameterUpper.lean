import OuterDiameterChain
import OuterLayerCounting

/-! Every triangle-free graph with a connected complement of a dominating set
has diameter at most twice the size of that set, minus one. -/
namespace OuterDiameter
open Finset SimpleGraph
set_option maxHeartbeats 8500000
set_option linter.unusedSectionVars false

private theorem walk_cross {V : Type*} {H : SimpleGraph V} (level : V→ℕ)
    (step : ∀ x y,H.Adj x y → level y≤level x+1 ∧ level x≤level y+1)
    {x y : V} (walk : H.Walk x y) {j : ℕ} (lo : level x≤j) (hi : j<level y) :
    ∃ u v,H.Adj u v ∧ level u=j ∧ level v=j+1 := by
  induction walk with
  | nil => omega
  | @cons u v w e _ ih =>
    by_cases mid : level v≤j
    · exact ih mid hi
    · have h := step u v e
      exact ⟨u,v,e,by omega,by omega⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

/-- Distance layers from a diameter endpoint, retaining the two boundary windows. -/
structure LayerProfile (S : Finset V) where
  source : V
  target : V
  left : ℕ
  right : ℕ
  ordered : left≤right
  right_le : right≤G.diam
  diameter_at : G.dist source target=G.diam
  vertexOutsideCard : right+1-left≤(univ\S).card
  outliers : left+(G.diam-right)≤(S.filter (Extreme (G.dist source) left right)).card
  extreme_mem : ∀ v,Extreme (G.dist source) left right v → v∈S
  first : 0<(S.filter (Near (G.dist source) left)).card
  last : 0<(S.filter (Near (G.dist source) (right+1))).card
  middle : ∀ j,left<j→j≤right→2≤(S.filter (Near (G.dist source) j)).card

theorem outer_layers (conn : G.Connected)
    (tri : ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c)
    {S : Finset V} (ok : OuterDominates G S) : Nonempty (LayerProfile G S) := by
  let _ : Nonempty V := conn.nonempty
  obtain ⟨s,t,st⟩ := G.exists_dist_eq_diam
  let L := G.diam
  let level (v : V) := G.dist s v
  have not_top : G.ediam≠⊤ := (connected_iff_ediam_ne_top (G:=G)).mp conn
  have capped (v : V) : level v≤L := dist_le_diam not_top
  have step (x y : V) (e : G.Adj x y) : level y≤level x+1 ∧ level x≤level y+1 := by
    have p : G.dist s y≤G.dist s x+G.dist x y := conn.dist_triangle
    have q : G.dist s x≤G.dist s y+G.dist y x := conn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e] at p
    rw [dist_eq_one_iff_adj.mpr e.symm] at q
    exact ⟨p,q⟩
  let U : Finset V := univ\S
  let Z := U.image level
  obtain ⟨ox⟩ := ok.2.nonempty
  have Znon : Z.Nonempty :=
    ⟨level ox.val,mem_image.mpr ⟨ox.val,mem_sdiff.mpr ⟨mem_univ _,ox.prop⟩,rfl⟩⟩
  let a := Z.min' Znon
  let b := Z.max' Znon
  have aZ : a∈Z := min'_mem _ _
  have bZ : b∈Z := max'_mem _ _
  obtain ⟨u,uU,hu⟩ := mem_image.mp aZ
  obtain ⟨v,vU,hv⟩ := mem_image.mp bZ
  have ua : u∉S := (mem_sdiff.mp uU).2
  have vb : v∉S := (mem_sdiff.mp vU).2
  have ab : a≤b := le_max' _ _ aZ
  have bL : b≤L := hv ▸ capped v
  have tL : level t=L := st
  have s0 : level s=0 := dist_self
  have every_layer (j : ℕ) (jL : j≤L) : ∃ x : V,level x=j := by
    by_cases zero : j=0
    · exact ⟨s,s0.trans zero.symm⟩
    · have h₁ : level s≤j-1 := by rw [s0]; exact Nat.zero_le _
      have h₂ : j-1<level t := by rw [tL]; omega
      obtain ⟨x,y,_,_,fy⟩ := walk_cross level step (conn s t).some h₁ h₂
      exact ⟨y,fy.trans (by omega)⟩
  let X := Iio a ∪ Ioc b L
  have extIn : X⊆(S.filter (Extreme level a b)).image level := by
    intro j mj
    have jside : j<a∨(b<j∧j≤L) := (mem_union.mp mj).elim
      (fun h=>Or.inl (mem_Iio.mp h)) (fun h=>Or.inr (mem_Ioc.mp h))
    have jL : j≤L := by rcases jside with h|h <;> omega
    obtain ⟨x,hx⟩ := every_layer j jL
    have ext : Extreme level a b x := by
      change level x<a∨b<level x
      rw [hx]
      exact jside.elim Or.inl (fun h=>Or.inr h.1)
    have xs : x∈S := by
      by_contra outsideS
      have p : j∈Z := mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,outsideS⟩,hx⟩
      have ra : a≤j := min'_le Z j p
      have rb : j≤b := le_max' Z j p
      rcases jside with h|h <;> omega
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xs,ext⟩,hx⟩
  have extCapacity : a+(L-b)≤(S.filter (Extreme level a b)).card := by
    have dis : Disjoint (Iio a) (Ioc b L) := by
      rw [Finset.disjoint_left]
      intro j la ra
      have x := mem_Iio.mp la
      have y := (mem_Ioc.mp ra).1
      omega
    have sizes : X.card=a+(L-b) := by
      dsimp [X]
      rw [card_union_of_disjoint dis,Nat.card_Iio,Nat.card_Ioc]
    exact sizes ▸ ((card_le_card extIn).trans card_image_le)
  have first : 0<(S.filter (Near level a)).card := by
    obtain ⟨d,ds,e⟩ := ok.1 u ua
    have h := step u d e
    rw [hu] at h
    exact card_pos.mpr ⟨d,mem_filter.mpr ⟨ds,⟨by omega,by omega⟩⟩⟩
  have last : 0<(S.filter (Near level (b+1))).card := by
    obtain ⟨d,ds,e⟩ := ok.1 v vb
    have h := step v d e
    rw [hv] at h
    exact card_pos.mpr ⟨d,mem_filter.mpr ⟨ds,⟨by omega,by omega⟩⟩⟩
  have mid (j : ℕ) (ja : a<j) (jb : j≤b) : 2≤(S.filter (Near level j)).card := by
    let T : Set V := {x|x∉S}
    let H := G.induce T
    let A : T := ⟨u,ua⟩
    let B : T := ⟨v,vb⟩
    have hA : level A.val≤j-1 := by change level u≤j-1; rw [hu]; omega
    have hB : j-1<level B.val := by change j-1<level v; rw [hv]; omega
    have Hstep (x y : T) (e : H.Adj x y) :
        level y.val≤level x.val+1 ∧ level x.val≤level y.val+1 := step x.val y.val e
    obtain ⟨p,q,pq,cp,cq⟩ := walk_cross (fun z : T=>level z.val) Hstep (ok.2 A B).some hA hB
    obtain ⟨d,ds,pd⟩ := ok.1 p.val p.prop
    obtain ⟨e,es,qe⟩ := ok.1 q.val q.prop
    have dif : d≠e := by
      intro de
      subst e
      exact tri d p.val q.val pd.symm qe.symm pq
    have fd := step p.val d pd
    have fe := step q.val e qe
    have cp' : level p.val=j-1 := cp
    have cq' : level q.val=j := by change level q.val=j-1+1 at cq; omega
    rw [cp'] at fd
    rw [cq'] at fe
    have Dm : d∈S.filter (Near level j) := mem_filter.mpr ⟨ds,⟨by omega,by omega⟩⟩
    have Em : e∈S.filter (Near level j) := mem_filter.mpr ⟨es,⟨by omega,by omega⟩⟩
    exact one_lt_card.mpr ⟨d,Dm,e,Em,dif⟩
  have sz : b+1-a≤U.card := by
    have cover : Icc a b⊆Z := by
      intro j hj
      obtain ⟨low,high⟩ := mem_Icc.mp hj
      by_cases e : j=a
      · exact e.symm ▸ aZ
      · let T : Set V := {x|x∉S}
        let H := G.induce T
        let A : T := ⟨u,ua⟩
        let B : T := ⟨v,vb⟩
        have hA : level A.val≤j-1 := by change level u≤j-1; rw [hu]; omega
        have hB : j-1<level B.val := by change j-1<level v; rw [hv]; omega
        have Hstep (x y : T) (e : H.Adj x y) :
            level y.val≤level x.val+1 ∧ level x.val≤level y.val+1 := step x.val y.val e
        obtain ⟨p,q,pq,cp,cq⟩ := walk_cross (fun z : T=>level z.val) Hstep (ok.2 A B).some hA hB
        change level q.val=j-1+1 at cq
        exact mem_image.mpr ⟨q.val,mem_sdiff.mpr ⟨mem_univ _,q.prop⟩,cq.trans (by omega)⟩
    have H := (card_le_card cover).trans card_image_le
    rw [Nat.card_Icc] at H
    exact H
  have forced (v : V) (e : Extreme level a b v) : v∈S := by
    by_contra hs
    have mem : level v∈Z := mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,hs⟩,rfl⟩
    have lo := min'_le Z _ mem
    have hi := le_max' Z _ mem
    rcases e with lo'|hi' <;> omega
  exact ⟨⟨s,t,a,b,ab,bL,tL,sz,extCapacity,forced,first,last,mid⟩⟩

theorem outer_set_diam (conn : G.Connected)
    (tri : ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c)
    {S : Finset V} (ok : OuterDominates G S) : G.diam+1≤2*S.card := by
  obtain ⟨P⟩ := outer_layers G conn tri ok
  exact window_bound (G.dist P.source) S P.ordered P.right_le P.outliers P.first P.last P.middle

theorem outer_gamma_diam (conn : G.Connected)
    (tri : ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c)
    (feasible : ∃ S : Finset V,OuterDominates G S) : G.diam+1≤2*gamma G := by
  obtain ⟨S,Sgood⟩ := feasible
  have enough : {n : ℕ | ∃ S : Finset V,OuterDominates G S ∧ S.card=n}.Nonempty :=
    ⟨S.card,S,Sgood,rfl⟩
  have mem := Nat.sInf_mem enough
  change ∃ D : Finset V,OuterDominates G D ∧ D.card=gamma G at mem
  obtain ⟨D,ok,eq⟩ := mem
  rw [←eq]
  exact outer_set_diam G conn tri ok

#print axioms outer_set_diam
#print axioms outer_gamma_diam
end OuterDiameter
