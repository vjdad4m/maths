import ChordalRestrained
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat

/-! Dirac's elimination lemma for finite chordal graphs, by minimal
separators. The proof uses the literal induced-cycle exclusion. -/
namespace ChordalElimination
open Finset SimpleGraph
open scoped Sym2
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def On (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := a∈S ∧ b∈S ∧ G.Adj a b
  symm := ⟨fun _ _ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h=>G.loopless.irrefl _ h.2.2⟩

omit [DecidableEq V] in
private theorem on_mono {S T : Finset V} (h : S⊆T) : On G S≤On G T :=
  fun _ _ e=>⟨h e.1,h e.2.1,e.2.2⟩

omit [DecidableEq V] in
private theorem on_le (S : Finset V) : On G S≤G := fun _ _ e=>e.2.2

omit [DecidableEq V] in
private theorem support_in {S : Finset V} {a b : V} (p : (On G S).Walk a b)
    (ha : a∈S) : ∀ x∈p.support,x∈S := by
  induction p with
  | @nil a =>
    intro x hx
    have e : x=a := by simpa using hx
    exact e.symm ▸ ha
  | @cons a b c e p ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ha
    · exact ih e.2.1 x hx

omit [DecidableEq V] in
private theorem reach_in {S : Finset V} {a b : V} (aS : a∈S)
    (h : (On G S).Reachable a b) : b∈S := by
  obtain ⟨p⟩ := h
  exact support_in p aS b p.end_mem_support

private theorem walk_exit {X : Type*} {H : SimpleGraph X} {P : X→Prop}
    {a b : X} (p : H.Walk a b) (ha : P a) (hb : ¬P b) :
    ∃ x y,H.Adj x y ∧ P x ∧ ¬P y := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @cons a b c e p ih =>
    by_cases h : P b
    · exact ih h hb
    · exact ⟨a,b,e,ha,h⟩

omit [DecidableEq V] in
private theorem eq_pair_iff {a b u v : V} :
    s(a,b)=s(u,v) ↔ (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  rw [Sym2.mk_eq_mk_iff (p := (a,b)) (q := (u,v))]
  simp [Prod.ext_iff]

omit [DecidableEq V] in
private theorem no_skip {H : SimpleGraph V} {a b : V} (p : H.Walk a b)
    (hp : p.length=H.dist a b) {i j : ℕ} (hj : j≤p.length)
    (e : H.Adj (p.getVert i) (p.getVert j)) : j ≤ i + 1 := by
  let w := (p.take i).append (Walk.cons e (p.drop j))
  have b := H.dist_le w
  simp only [← hp,show w=(p.take i).append (Walk.cons e (p.drop j)) by rfl,
    Walk.length_append,Walk.take_length,Walk.length_cons,Walk.drop_length] at b
  omega

omit [DecidableEq V] in
private theorem chordless_lift {S : Finset V} {a b : V} (ha : a∈S)
    (p : (On G S).Walk a b) (hp : p.length=(On G S).dist a b) :
    (p.mapLe (on_le S)).IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges,Walk.support_mapLe_eq_support,Walk.edges_mapLe_eq_edges]
  intro x y hx hy e
  have xS := support_in p ha x hx
  have yS := support_in p ha y hy
  have e' : (On G S).Adj x y := ⟨xS,yS,e⟩
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have ne : i≠j := fun e₀=>e.ne (hi.symm.trans (e₀ ▸ hj))
  rcases lt_or_gt_of_ne ne with ht|ht
  · have adj : (On G S).Adj (p.getVert i) (p.getVert j) := by rw [hi,hj]; exact e'
    have h := no_skip p hp hjl adj
    have eq : j=i+1 := by omega
    exact (p.mk_mem_edges_iff_exists).mpr ⟨i,by omega,by rw [←eq,hi,hj]⟩
  · have adj : (On G S).Adj (p.getVert j) (p.getVert i) := by rw [hi,hj]; exact e'.symm
    have h := no_skip p hp hil adj
    have eq : i=j+1 := by omega
    exact (p.mk_mem_edges_iff_exists).mpr ⟨j,by omega,by rw [←eq,hi,hj,Sym2.eq_swap]⟩

def Sep (G : SimpleGraph V) (S : Finset V) (a b : V) (T : Finset V) : Prop :=
  T⊆S ∧ a∉T ∧ b∉T ∧ ¬(On G (S\T)).Reachable a b

def MinSep (G : SimpleGraph V) (S : Finset V) (a b : V) (T : Finset V) : Prop :=
  Sep G S a b T ∧ ∀ t∈T,(On G (S\T.erase t)).Reachable a b

private theorem sep_exists {S : Finset V} {a b : V}
    (aS : a∈S) (bS : b∈S) (ne : a≠b) (nonedge : ¬G.Adj a b) :
    ∃ T : Finset V,MinSep G S a b T := by
  classical
  let T₀ := (S.erase a).erase b
  have h₀ : Sep G S a b T₀ := by
    refine ⟨(erase_subset _ _).trans (erase_subset _ _),?_,?_,?_⟩
    · simp [T₀]
    · simp [T₀]
    · have kept : S\T₀ ⊆ ({a,b}:Finset V) := by
        intro v hv
        by_contra hb
        have hne : v≠a ∧ v≠b := by simpa using hb
        have win := (mem_sdiff.mp hv).1
        exact (mem_sdiff.mp hv).2 (mem_erase.mpr ⟨hne.2,mem_erase.mpr ⟨hne.1,win⟩⟩)
      have ge : On G (S\T₀)=⊥ := by
        ext u v
        constructor
        · intro adj
          have hu := kept adj.1
          have hv := kept adj.2.1
          simp only [mem_insert,mem_singleton] at hu hv
          rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
          · exact (G.loopless.irrefl _ adj.2.2).elim
          · exact (nonedge adj.2.2).elim
          · exact (nonedge adj.2.2.symm).elim
          · exact (G.loopless.irrefl _ adj.2.2).elim
        · exact False.elim
      rw [ge,reachable_bot]
      exact ne
  let L := S.powerset.filter (Sep G S a b)
  have ex : L.Nonempty := ⟨T₀,mem_filter.mpr ⟨mem_powerset.mpr h₀.1,h₀⟩⟩
  obtain ⟨T,hT,min⟩ := exists_min_image L Finset.card ex
  have sep := (mem_filter.mp hT).2
  refine ⟨T,sep,?_⟩
  intro t ht
  by_contra he
  have sub : T.erase t⊆S := (erase_subset _ _).trans sep.1
  have h : Sep G S a b (T.erase t) :=
    ⟨sub,fun h=>sep.2.1 (mem_of_mem_erase h),fun h=>sep.2.2.1 (mem_of_mem_erase h),he⟩
  have lb := min (T.erase t) (mem_filter.mpr ⟨mem_powerset.mpr sub,h⟩)
  exact (not_le_of_gt (card_lt_card (erase_ssubset ht))) lb

private theorem touch_side {S T : Finset V} {a b : V}
    (h : MinSep G S a b T) (aS : a∈S) {t : V} (ht : t∈T) :
    ∃ x∈S\T,(On G (S\T)).Reachable a x ∧ G.Adj t x := by
  let R (x : V) := (On G (S\T)).Reachable a x
  have ha : a∈S\T := mem_sdiff.mpr ⟨aS,h.1.2.1⟩
  obtain ⟨p⟩ := h.2 t ht
  obtain ⟨x,y,e,hx,hy⟩ := walk_exit (P:=R) p Reachable.rfl h.1.2.2.2
  have xS := reach_in ha hx
  have yt : y=t := by
    by_contra n
    have yK := mem_sdiff.mp e.2.1
    have yS : y∈S\T := mem_sdiff.mpr ⟨yK.1,fun h=>yK.2 (mem_erase.mpr ⟨n,h⟩)⟩
    exact hy (hx.trans ((show (On G (S\T)).Adj x y from ⟨xS,yS,e.2.2⟩).reachable))
  exact ⟨x,xS,hx,yt ▸ e.2.2.symm⟩


private noncomputable def comp (G : SimpleGraph V) (S : Finset V) (a : V) : Finset V := by
  classical
  exact S.filter (fun v=>(On G S).Reachable a v)

omit [DecidableEq V] in
private theorem comp_mem {S : Finset V} {a x : V} :
    x∈comp G S a ↔ x∈S ∧ (On G S).Reachable a x := by
  classical
  exact mem_filter

private noncomputable def walk_inside_comp {S : Finset V} {a x y : V}
    (p : (On G S).Walk x y) (hx : x∈comp G S a) : (On G (comp G S a)).Walk x y := by
  induction p with
  | nil => exact .nil
  | @cons v w z e p ih =>
    have wC : w∈comp G S a := comp_mem.mpr ⟨e.2.1,(comp_mem.mp hx).2.trans e.reachable⟩
    exact .cons ⟨hx,wC,e.2.2⟩ (ih wC)

omit [DecidableEq V] in
private theorem comp_no_cross {S : Finset V} {a b x y : V}
    (n : ¬(On G S).Reachable a b) (hx : x∈comp G S a) (hy : y∈comp G S b) :
    ¬G.Adj x y := by
  intro adj
  have E : (On G S).Adj x y := ⟨(comp_mem.mp hx).1,(comp_mem.mp hy).1,adj⟩
  exact n (((comp_mem.mp hx).2.trans E.reachable).trans (comp_mem.mp hy).2.symm)

omit [DecidableEq V] in
private theorem comp_disjoint {S : Finset V} {a b : V} (n : ¬(On G S).Reachable a b) :
    Disjoint (comp G S a) (comp G S b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact n ((comp_mem.mp hx).2.trans (comp_mem.mp hy).2.symm)

omit [DecidableEq V] in
private theorem path_in_comp {S : Finset V} {a x y : V}
    (hx : x∈comp G S a) (hy : y∈comp G S a) :
    (On G (comp G S a)).Reachable x y := by
  obtain ⟨p⟩ := (comp_mem.mp hx).2.symm.trans (comp_mem.mp hy).2
  exact ⟨walk_inside_comp p hx⟩

omit [DecidableEq V] in
private theorem length_ge_two {a b : V} (p : G.Walk a b) (hne : a≠b)
    (n : ¬G.Adj a b) : 2≤p.length := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons e p =>
    cases p with
    | nil => exact (n e).elim
    | cons e' q => simp [Walk.length_cons]

private theorem detour_in_comp {S : Finset V} {a s t : V} (hne : s≠t)
    (nonadj : ¬G.Adj s t) (hx : ∃ x∈comp G S a,G.Adj s x)
    (hy : ∃ y∈comp G S a,G.Adj t y) :
    ∃ p : G.Walk s t, p.IsPath ∧ p.IsChordless ∧ 2≤p.length ∧
      ∀ v∈p.support, v≠s → v≠t → v∈comp G S a := by
  classical
  let C := comp G S a
  let T := insert s (insert t C)
  let H := On G T
  have ss : s∈T := mem_insert_self _ _
  have tt : t∈T := mem_insert_of_mem (mem_insert_self _ _)
  have mob : C⊆T := (subset_insert _ _).trans (subset_insert _ _)
  obtain ⟨x,hxc,ex⟩ := hx
  obtain ⟨y,hyc,ey⟩ := hy
  have su : (On G T).Adj s x := ⟨ss,mob hxc,ex⟩
  have tv : (On G T).Adj y t := ⟨mob hyc,tt,ey.symm⟩
  have r : H.Reachable s t :=
    (su.reachable.trans ((path_in_comp hxc hyc).mono (on_mono mob))).trans tv.reachable
  obtain ⟨p,hp⟩ := r.exists_walk_length_eq_dist
  let p' := p.mapLe (on_le T)
  refine ⟨p',(p.isPath_of_length_eq_dist hp).mapLe (on_le T),
    chordless_lift ss p hp,length_ge_two p' hne nonadj,?_⟩
  intro v hv ns nt
  have hv' : v∈p.support := by simpa only [p',Walk.support_mapLe_eq_support] using hv
  have vT := support_in p ss v hv'
  exact (mem_insert.mp ((mem_insert.mp vT).resolve_left ns)).resolve_left nt

omit [DecidableEq V] in
private theorem start_not_tail {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    a∉p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support,List.nodup_cons] at h
  exact h.1

private theorem glued_chordless_cycle {s t : V} {A B : Finset V}
    (p : G.Walk s t) (q : G.Walk t s)
    (hp : p.IsPath) (hq : q.IsPath) (hcP : p.IsChordless) (hcQ : q.IsChordless)
    (lp : 2≤p.length) (lq : 2≤q.length)
    (hA : ∀ v∈p.support,v≠s → v≠t → v∈A)
    (hB : ∀ v∈q.support,v≠s → v≠t → v∈B)
    (dis : Disjoint A B) (no : ∀ a∈A,∀ b∈B,¬G.Adj a b) :
    (p.append q).IsCycle ∧ (p.append q).IsChordless ∧ 4≤(p.append q).length := by
  classical
  have hd : p.support.tail.Disjoint q.support.tail := by
    rw [List.disjoint_left]
    intro x hP hQ
    have ns : x≠s := fun h=>start_not_tail hp (h ▸ hP)
    have nt : x≠t := fun h=>start_not_tail hq (h ▸ hQ)
    have ps : x∈p.support := List.mem_of_mem_tail hP
    have qs : x∈q.support := List.mem_of_mem_tail hQ
    exact Finset.disjoint_left.mp dis (hA x ps ns nt) (hB x qs ns nt)
  have cyc : (p.append q).IsCycle := hp.isCycle_append hq hd (Or.inl (by omega))
  have cx {x : V} (h : x∉p.support) : x≠s ∧ x≠t :=
    ⟨fun e=>h (e.symm ▸ p.start_mem_support),fun e=>h (e.symm ▸ p.end_mem_support)⟩
  have cy {y : V} (h : y∉q.support) : y≠s ∧ y≠t :=
    ⟨fun e=>h (e.symm ▸ q.end_mem_support),fun e=>h (e.symm ▸ q.start_mem_support)⟩
  refine ⟨cyc,?_,by rw [Walk.length_append]; omega⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb e
  have ap : a∈p.support ∨ a∈q.support := (p.mem_support_append_iff q).mp ha
  have bp : b∈p.support ∨ b∈q.support := (p.mem_support_append_iff q).mp hb
  rw [Walk.edges_append,List.mem_append]
  by_cases aP : a∈p.support
  · by_cases bP : b∈p.support
    · exact Or.inl (hcP.mem_edges aP bP e)
    · have bQ := bp.resolve_left bP
      by_cases aQ : a∈q.support
      · exact Or.inr (hcQ.mem_edges aQ bQ e)
      · exact (no a (hA a aP (cy aQ).1 (cy aQ).2) b (hB b bQ (cx bP).1 (cx bP).2) e).elim
  · have aQ := ap.resolve_left aP
    by_cases bQ : b∈q.support
    · exact Or.inr (hcQ.mem_edges aQ bQ e)
    · have bP := bp.resolve_right bQ
      exact (no b (hA b bP (cy bQ).1 (cy bQ).2) a (hB a aQ (cx aP).1 (cx aP).2) e.symm).elim

def CliqueOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a∈S,∀ b∈S,a≠b → G.Adj a b

private theorem min_separator_clique (hc : ChordalRestrained.Chordal G)
    {S T : Finset V} {a b : V} (h : MinSep G S a b T) (aS : a∈S) (bS : b∈S) :
    CliqueOn G T := by
  intro s hs t ht ne
  by_contra no
  have rev : MinSep G S b a T :=
    ⟨⟨h.1.1,h.1.2.2.1,h.1.2.1,fun e=>h.1.2.2.2 e.symm⟩,fun x hx=>(h.2 x hx).symm⟩
  have near {x : V} (hx : x∈T) :
      (∃ v∈comp G (S\T) a,G.Adj x v) ∧ (∃ v∈comp G (S\T) b,G.Adj x v) := by
    obtain ⟨v,hv,vr,ex⟩ := touch_side h aS hx
    obtain ⟨w,hw,wr,ey⟩ := touch_side rev bS hx
    exact ⟨⟨v,comp_mem.mpr ⟨hv,vr⟩,ex⟩,⟨w,comp_mem.mpr ⟨hw,wr⟩,ey⟩⟩
  obtain ⟨p,hp,hpc,lp,hA⟩ := detour_in_comp ne no (near hs).1 (near ht).1
  obtain ⟨q,hq,hqc,lq,hB⟩ := detour_in_comp ne.symm (fun e=>no e.symm) (near ht).2 (near hs).2
  have sm : ∀ v∈q.support,v≠s → v≠t → v∈comp G (S\T) b :=
    fun v hv x y=>hB v hv y x
  have rn := h.1.2.2.2
  have ⟨cy,c,n⟩ := glued_chordless_cycle p q hp hq hpc hqc lp lq hA sm
    (comp_disjoint rn) (fun _ hx _ hy=>comp_no_cross rn hx hy)
  have k := hc s (p.append q) cy c
  omega


def SimplicialOn (G : SimpleGraph V) (S : Finset V) (a : V) : Prop :=
  ∀ x∈S,∀ y∈S,x≠y → G.Adj a x → G.Adj a y → G.Adj x y

omit [DecidableEq V] in
private theorem simp_of_clique {S : Finset V} (h : CliqueOn G S) (v : V) :
    SimplicialOn G S v := fun x hx y hy ne _ _ => h x hx y hy ne

omit [DecidableEq V] in
private theorem lift_simp {S R : Finset V} {v : V}
    (h : SimplicialOn G R v) (sub : ∀ x∈S,G.Adj v x→x∈R) :
    SimplicialOn G S v :=
  fun x hx y hy ne ex ey=>h x (sub x hx ex) y (sub y hy ey) ne ex ey

private theorem clique_or_two (hc : ChordalRestrained.Chordal G) (S : Finset V) :
    CliqueOn G S ∨
      ∃ a∈S,∃ b∈S,a≠b ∧ ¬G.Adj a b ∧ SimplicialOn G S a ∧ SimplicialOn G S b := by
  classical
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases q : CliqueOn G S
    · exact Or.inl q
    · apply Or.inr
      have ex : ∃ a∈S,∃ b∈S,a≠b ∧ ¬G.Adj a b := by
        by_contra no
        apply q
        intro a ha b hb ne
        by_contra e
        exact no ⟨a,ha,b,hb,ne,e⟩
      obtain ⟨a,ha,b,hb,ne,e⟩ := ex
      obtain ⟨T,ht⟩ := sep_exists ha hb ne e
      let U := S\T
      let A := comp G U a
      let L := A∪T
      let R := S\A
      have TQ := min_separator_clique hc ht ha hb
      have aA : a∈A := comp_mem.mpr ⟨mem_sdiff.mpr ⟨ha,ht.1.2.1⟩,Reachable.rfl⟩
      have bA : b∉A := fun h=>ht.1.2.2.2 (comp_mem.mp h).2
      have ASub : A⊆S := fun x hx=>(mem_sdiff.mp (comp_mem.mp hx).1).1
      have LSub : L⊆S := union_subset ASub ht.1.1
      have RSub : R⊆S := sdiff_subset
      have anL : a∈L := mem_union_left _ aA
      have bnR : b∈R := mem_sdiff.mpr ⟨hb,bA⟩
      have bnL : b∉L := fun h=>(mem_union.mp h).elim bA ht.1.2.2.1
      have anR : a∉R := fun h=>(mem_sdiff.mp h).2 aA
      have ltL : L.card<n := by
        rw [← hN]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨LSub,fun e=>bnL (e.symm ▸ hb)⟩)
      have ltR : R.card<n := by
        rw [← hN]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨RSub,fun e=>anR (e.symm ▸ ha)⟩)
      have l : ∃ x∈A,SimplicialOn G L x := by
        rcases ih L.card ltL (S:=L) rfl with lc|⟨x,hx,y,hy,nd,nad,sx,sy⟩
        · exact ⟨a,aA,simp_of_clique lc a⟩
        · rcases mem_union.mp hx with xa|xt
          · exact ⟨x,xa,sx⟩
          · rcases mem_union.mp hy with ya|yt
            · exact ⟨y,ya,sy⟩
            · exact (nad (TQ x xt y yt nd)).elim
      have r : ∃ y∈R,y∉T ∧ SimplicialOn G R y := by
        rcases ih R.card ltR (S:=R) rfl with rc|⟨x,hx,y,hy,nd,nad,sx,sy⟩
        · exact ⟨b,bnR,ht.1.2.2.1,simp_of_clique rc b⟩
        · by_cases xt : x∈T
          · have yt : y∉T := fun Y=>nad (TQ x xt y Y nd)
            exact ⟨y,hy,yt,sy⟩
          · exact ⟨x,hx,xt,sx⟩
      obtain ⟨x,hx,sx⟩ := l
      obtain ⟨y,hy,yT,sy⟩ := r
      have ya : y∉A := (mem_sdiff.mp hy).2
      have yS : y∈S := (mem_sdiff.mp hy).1
      have eSep {u v : V} (uA : u∈A) (vS : v∈S) (vT : v∉T) (adj : G.Adj u v) : v∈A := by
        have hU : v∈U := mem_sdiff.mpr ⟨vS,vT⟩
        have E : (On G U).Adj u v := ⟨(comp_mem.mp uA).1,hU,adj⟩
        exact comp_mem.mpr ⟨hU,(comp_mem.mp uA).2.trans E.reachable⟩
      refine ⟨x,ASub hx,y,yS,fun z=>ya (z ▸ hx),fun e=>ya (eSep hx yS yT e),?_,?_⟩
      · apply lift_simp sx
        intro w hw ex
        by_cases wT : w∈T
        · exact mem_union_right _ wT
        · exact mem_union_left _ (eSep hx hw wT ex)
      · apply lift_simp sy
        intro w hw ey
        exact mem_sdiff.mpr ⟨hw,fun wA=>ya (eSep wA yS yT ey.symm)⟩

theorem dirac (hc : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) (S : Finset V) :
    CliqueOn G S ∨
      ∃ a∈S,∃ b∈S,a≠b ∧ ¬G.Adj a b ∧ SimplicialOn G S a ∧ SimplicialOn G S b :=
  clique_or_two (ChordalRestrained.chordal_of_no_induced hc) S

theorem simplicial_exists (hc : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G))
    {S : Finset V} (hne : S.Nonempty) : ∃ v∈S,SimplicialOn G S v := by
  rcases dirac hc S with h|⟨a,ha,b,hb,ne,ab,sa,sb⟩
  · obtain ⟨v,hv⟩ := hne
    exact ⟨v,hv,simp_of_clique h v⟩
  · exact ⟨a,ha,sa⟩


private theorem rank_on (hc : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) (S : Finset V) :
    ∃ r : V→ℕ, Set.InjOn r (↑S : Set V) ∧
      ∀ a∈S,∀ b∈S,∀ c∈S,r a<r b → r a<r c → b≠c →
        G.Adj a b → G.Adj a c → G.Adj b c := by
  classical
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : S.Nonempty
    · obtain ⟨v,hv,hs⟩ := simplicial_exists hc h
      obtain ⟨r,inj,E⟩ := ih (S.erase v).card (by
        rw [← hN]
        exact card_lt_card (erase_ssubset hv)) (S := S.erase v) rfl
      let g (x : V) := if x=v then 0 else r x+1
      refine ⟨g,?_,?_⟩
      · intro a ha b hb eq
        by_cases av : a=v <;> by_cases bv : b=v
        · exact av.trans bv.symm
        · simp [g,av,bv] at eq
        · simp [g,av,bv] at eq
        · have ra : a∈S.erase v := mem_erase.mpr ⟨av,ha⟩
          have rb : b∈S.erase v := mem_erase.mpr ⟨bv,hb⟩
          apply inj ra rb
          simpa [g,av,bv] using eq
      · intro a ha b hb c hc' ab ac ne e f
        by_cases av : a=v
        · subst a
          exact hs b hb c hc' ne e f
        · have bv : b≠v := by
            intro eq
            simp [g,av,eq] at ab
          have cv : c≠v := by
            intro eq
            simp [g,av,eq] at ac
          exact E a (mem_erase.mpr ⟨av,ha⟩) b (mem_erase.mpr ⟨bv,hb⟩)
            c (mem_erase.mpr ⟨cv,hc'⟩) (by simpa [g,av,bv] using ab)
            (by simpa [g,av,cv] using ac) ne e f
    · have hS : S=∅ := not_nonempty_iff_eq_empty.mp h
      subst S
      refine ⟨fun _=>0,?_,?_⟩
      · intro a ha; exact (notMem_empty _ ha).elim
      · intro a ha; exact (notMem_empty _ ha).elim

theorem elimination_order [Fintype V] (hc : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) :
    ∃ r : V→ℕ, Function.Injective r ∧
    ∀ a b c, r a<r b → r a<r c → b≠c → G.Adj a b → G.Adj a c → G.Adj b c := by
  obtain ⟨r,hi,rE⟩ := rank_on hc (univ : Finset V)
  exact ⟨r,fun a b=>hi (mem_univ a) (mem_univ b),
    fun a b c=>rE a (mem_univ a) b (mem_univ b) c (mem_univ c)⟩

def IndepOn (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ a∈I,∀ b∈I,¬G.Adj a b

def Partition (G : SimpleGraph V) (S : Finset V) (P : Finset (Finset V)) : Prop :=
  (∀ U∈P,U.Nonempty ∧ CliqueOn G U) ∧
  P.biUnion id=S ∧ ∀ U∈P,∀ W∈P,U≠W → Disjoint U W

private theorem close_clique {S : Finset V} {v : V} (hv : v∈S)
    (h : SimplicialOn G S v) :
    ∃ B⊆S,v∈B ∧ CliqueOn G B ∧ ∀ u∈S\B,¬G.Adj v u := by
  classical
  let B := S.filter (fun u=>u=v ∨ G.Adj v u)
  have bs : B⊆S := filter_subset _ _
  have vb : v∈B := mem_filter.mpr ⟨hv,Or.inl rfl⟩
  refine ⟨B,bs,vb,?_,?_⟩
  · intro a ha b hb ne
    rcases (mem_filter.mp ha).2 with rfl|ea <;> rcases (mem_filter.mp hb).2 with rfl|eb
    · exact (ne rfl).elim
    · exact eb
    · exact ea.symm
    · exact h a (bs ha) b (bs hb) ne ea eb
  · intro u hu eu
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,Or.inr eu⟩)

/-- Each finite induced vertex set has a clique partition and an independent
set with exactly the same number of vertices as there are partition parts. -/
theorem partition_transversal (hc : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G))
    (S : Finset V) :
    ∃ P : Finset (Finset V),∃ I⊆S,Partition G S P ∧ IndepOn G I ∧ P.card=I.card := by
  classical
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨v,hv,hs⟩ := simplicial_exists hc hn
      obtain ⟨B,bS,vB,bQ,bOut⟩ := close_clique hv hs
      let R := S\B
      have rS : R⊆S := sdiff_subset
      have vR : v∉R := fun h=>(mem_sdiff.mp h).2 vB
      have lt : R.card<n := by
        rw [← hN]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨rS,fun e=>vR (e.symm ▸ hv)⟩)
      obtain ⟨P,I,iR,hP,hI,hC⟩ := ih R.card lt (S:=R) rfl
      have pR {C : Finset V} (hC : C∈P) : C⊆R := by
        intro u hu
        rw [←hP.2.1]
        exact mem_biUnion.mpr ⟨C,hC,hu⟩
      have Bn : B∉P := fun h => vR (pR h vB)
      refine ⟨insert B P,insert v I,insert_subset hv (iR.trans rS),⟨?_,?_,?_⟩,?_,?_⟩
      · intro D hD
        rcases mem_insert.mp hD with rfl|hD
        · exact ⟨⟨v,vB⟩,bQ⟩
        · exact hP.1 D hD
      · rw [biUnion_insert,hP.2.1]
        exact union_sdiff_of_subset bS
      · intro C hC D hD ne
        rcases mem_insert.mp hC with hCB|hCP
        · subst C
          rcases mem_insert.mp hD with hDB|hDP
          · exact (ne hDB.symm).elim
          · exact Finset.disjoint_left.mpr fun w hw hd=>(mem_sdiff.mp (pR hDP hd)).2 hw
        · rcases mem_insert.mp hD with hDB|hDP
          · subst D
            exact Finset.disjoint_left.mpr fun w hw hd=>(mem_sdiff.mp (pR hCP hw)).2 hd
          · exact hP.2.2 C hCP D hDP ne
      · intro a ha b hb
        rcases mem_insert.mp ha with hav|hai
        · subst a
          rcases mem_insert.mp hb with hbv|hbi
          · subst b; exact G.loopless.irrefl _
          · exact bOut b (iR hbi)
        · rcases mem_insert.mp hb with hbv|hbi
          · subst b; exact fun g=>bOut a (iR hai) g.symm
          · exact hI a hai b hbi
      · rw [card_insert_of_notMem Bn,card_insert_of_notMem (fun hh=>vR (iR hh)),hC]
    · have h : S=∅ := not_nonempty_iff_eq_empty.mp hn
      subst S
      exact ⟨∅,∅,empty_subset _,by simp [Partition],by simp [IndepOn],rfl⟩

private theorem indep_le_cover {I : Finset V} {P : Finset (Finset V)}
    (hi : IndepOn G I) (clique : ∀ C∈P,CliqueOn G C)
    (covers : I⊆P.biUnion id) : I.card≤P.card := by
  classical
  have asg (u : I) : ∃ C∈P,u.val∈C := mem_biUnion.mp (covers u.property)
  choose c hc h using asg
  let f (u : I) : P := ⟨c u,hc u⟩
  have inj : Function.Injective f := by
    intro a b eq
    by_contra n
    have H : c a=c b := congrArg Subtype.val eq
    have a1 := h a
    have b1 := H.symm ▸ h b
    have ns : a.val≠b.val := fun e=>n (Subtype.ext e)
    exact hi _ a.property _ b.property (clique _ (hc a) _ a1 _ b1 ns)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

noncomputable def cliqueCoverNum [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ P : Finset (Finset V),P.card=n ∧
    (∀ S∈P,CliqueOn G S) ∧ P.biUnion id=univ}

theorem normalized_498 [Fintype V] (hc : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) :
    G.indepNum=cliqueCoverNum G := by
  classical
  obtain ⟨P,I,_,hP,hI,e⟩ := partition_transversal hc (univ : Finset V)
  have opt : P.card ∈ {n | ∃ Q : Finset (Finset V),Q.card=n ∧
      (∀ S∈Q,CliqueOn G S) ∧ Q.biUnion id=univ} :=
    ⟨P,rfl,fun S h=>(hP.1 S h).2,hP.2.1⟩
  obtain ⟨Q,hQ,hq,hcov⟩ : ∃ Q : Finset (Finset V),Q.card=cliqueCoverNum G ∧
      (∀ S∈Q,CliqueOn G S) ∧ Q.biUnion id=univ :=
    Nat.sInf_mem (s:={n | ∃ Q : Finset (Finset V),Q.card=n ∧
      (∀ S∈Q,CliqueOn G S) ∧ Q.biUnion id=univ}) ⟨_,opt⟩
  have indep : G.IsIndepSet (↑I : Set V) := fun _ ha _ hb _=>hI _ ha _ hb
  have A : I.card≤G.indepNum := indep.card_le_indepNum
  obtain ⟨J,hJ⟩ := G.exists_isNIndepSet_indepNum
  have JI : IndepOn G J := by
    intro a ha b hb adj
    exact hJ.isIndepSet ha hb adj.ne adj
  have B : G.indepNum ≤ P.card := by
    rw [←hJ.card_eq]
    exact indep_le_cover JI (fun S h=>(hP.1 S h).2) (by rw [hP.2.1]; exact subset_univ _)
  have C : cliqueCoverNum G≤P.card := Nat.sInf_le opt
  have D : I.card≤cliqueCoverNum G := hQ ▸ indep_le_cover hI hq (by rw [hcov]; exact subset_univ _)
  omega

def ClawFree (G : SimpleGraph V) : Prop :=
  ∀ v a b c,G.Adj v a → G.Adj v b → G.Adj v c →
    a≠b → a≠c → b≠c → ¬G.Adj a b → ¬G.Adj a c → ¬G.Adj b c → False

/-- Each neighborhood can be partitioned into at most two cliques. -/
theorem two_cliques_in_neighborhood [Fintype V] [DecidableRel G.Adj]
    (hc : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) (hf : ClawFree G) (v : V) :
    ∃ A B : Finset V, CliqueOn G A ∧ CliqueOn G B ∧ Disjoint A B ∧
      A∪B=G.neighborFinset v := by
  classical
  let S := G.neighborFinset v
  by_cases hn : S.Nonempty
  · obtain ⟨s,hs,hsimp⟩ := simplicial_exists hc hn
    obtain ⟨A,aS,sA,hA,hout⟩ := close_clique hs hsimp
    let B := S\A
    have hB : CliqueOn G B := by
      intro a ha b hb ne
      by_contra h
      have as : a≠s := fun e=>(mem_sdiff.mp ha).2 (e.symm ▸ sA)
      have bs : b≠s := fun e=>(mem_sdiff.mp hb).2 (e.symm ▸ sA)
      have K {z : V} (hz : z∈S) : G.Adj v z := (G.mem_neighborFinset _ _).mp hz
      exact hf v s a b (K hs) (K (mem_sdiff.mp ha).1) (K (mem_sdiff.mp hb).1)
        as.symm bs.symm ne (hout a ha) (hout b hb) h
    exact ⟨A,B,hA,hB,Finset.disjoint_sdiff,union_sdiff_of_subset aS⟩
  · have hs : S=∅ := not_nonempty_iff_eq_empty.mp hn
    exact ⟨∅,∅,by simp [CliqueOn],by simp [CliqueOn],by simp,by simpa using hs.symm⟩

theorem normalized_282 [Fintype V] [DecidableRel G.Adj]
    (hc : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) (hf : ClawFree G) (v : V) :
    G.degree v+2≤2*G.cliqueNum := by
  classical
  obtain ⟨A,B,hA,hB,dis,e⟩ := two_cliques_in_neighborhood hc hf v
  have subA : A⊆G.neighborFinset v := e ▸ subset_union_left
  have subB : B⊆G.neighborFinset v := e ▸ subset_union_right
  have bound {X : Finset V} (h : CliqueOn G X) (sub : X⊆G.neighborFinset v) :
      X.card+1≤G.cliqueNum := by
    have nv : v∉X := fun w=>G.notMem_neighborFinset_self _ (sub w)
    have hCliq : G.IsClique (↑(insert v X):Set V) := by
      intro a ha b hb ne
      change a∈insert v X at ha
      change b∈insert v X at hb
      rcases mem_insert.mp ha with hav|haX
      · subst a
        rcases mem_insert.mp hb with hbv|hbX
        · exact (ne hbv.symm).elim
        · exact (G.mem_neighborFinset _ _).mp (sub hbX)
      · rcases mem_insert.mp hb with hbv|hbX
        · subst b
          exact ((G.mem_neighborFinset _ _).mp (sub haX)).symm
        · exact h a haX b hbX ne
    have L := hCliq.card_le_cliqueNum
    rwa [card_insert_of_notMem nv] at L
  have ac := bound hA subA
  have bc := bound hB subB
  have sum := congrArg Finset.card e
  rw [card_union_of_disjoint dis,card_neighborFinset_eq_degree] at sum
  omega

#print axioms elimination_order
#print axioms dirac
#print axioms simplicial_exists
#print axioms normalized_498
#print axioms normalized_282
end ChordalElimination
