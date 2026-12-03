import PathSingleRainbow
import DoubleRomanPathRigidity

open Finset SimpleGraph ClawFreeTree CompleteCycle PathSingleRainbow
open private neighbors_cap from ExactPathTotal
open private first_neighbor last_neighbor from DoubleRomanPathRigidity

namespace PathTwoRainbow
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

def code {n : ℕ} (v : Fin n) : Option (Fin 2) :=
  if v.val%2=0 then some (if v.val%4=0 then 0 else 1)
  else if v.val+1=n then some 0 else none

theorem code_valid (n : ℕ) : Feasible (pathGraph n) (@code n) := by
  intro v vn j
  have odd : v.val%2≠0 := by intro h; simp [code,h] at vn
  have ni : v.val+1≠n := by intro h; simp [code,odd,h] at vn
  have q := v.isLt
  let l : Fin n := ⟨v.val-1,by omega⟩
  let r : Fin n := ⟨v.val+1,by omega⟩
  have al : (pathGraph n).Adj v l := pathGraph_adj.mpr (Or.inr (by change v.val-1+1=v.val; omega))
  have ar : (pathGraph n).Adj v r := pathGraph_adj.mpr (Or.inl rfl)
  have lv : l.val%2=0 := by dsimp [l]; omega
  have rv : r.val%2=0 := by dsimp [r]; omega
  by_cases e : v.val%4=1
  · have lc : l.val%4=0 := by dsimp [l]; omega
    have rc : r.val%4≠0 := by dsimp [r]; omega
    fin_cases j
    · exact ⟨l,al,by simp [code,lv,lc]⟩
    · exact ⟨r,ar,by simp [code,rv,rc]⟩
  · have lc : l.val%4≠0 := by dsimp [l]; omega
    have rc : r.val%4=0 := by dsimp [r]; omega
    fin_cases j
    · exact ⟨r,ar,by simp [code,rv,rc]⟩
    · exact ⟨l,al,by simp [code,lv,lc]⟩

theorem code_size (n : ℕ) : ColorWeight (@code n)≤n/2+1 := by
  let E := (univ : Finset (Fin n)).filter (fun v=>v.val%2=0)
  let R := (univ : Finset (Fin n)).filter (fun v=>v.val%2≠0 ∧ v.val+1=n)
  have sub : (univ.filter (fun v : Fin n=>code v≠none))⊆E∪R := by
    intro a h
    have col := (mem_filter.mp h).2
    by_cases e : a.val%2=0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    · have endp : a.val+1=n := by by_contra hh; simp [code,e,hh] at col
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e,endp⟩)
  have szE : E.card=(n+1)/2 := by simpa [E] using color_count n 0 (by decide)
  have szR : R.card≤1 := by
    by_contra! z
    obtain ⟨a,am,b,bm,ab⟩ := one_lt_card.mp z
    have x := (mem_filter.mp am).2.2
    have y := (mem_filter.mp bm).2.2
    exact ab (Fin.ext (by omega))
  have bound := (card_le_card sub).trans (card_union_le E R)
  change ColorWeight (@code n)≤E.card+R.card at bound
  by_cases e : n%2=0
  · omega
  · have n1 : n%2=1 := by omega
    have empty : R=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have h := (mem_filter.mp ha).2
      omega
    rw [empty,card_empty] at bound
    omega

private theorem two_witnesses {n : ℕ} {f : Fin n→Option (Fin 2)} (h : Feasible (pathGraph n) f)
    {v : Fin n} (vh : f v=none) :
    ∃ a b,a≠b ∧ (pathGraph n).Adj v a ∧ (pathGraph n).Adj v b ∧ f a=some 0 ∧ f b=some 1 := by
  obtain ⟨a,va,fa⟩ := h v vh 0
  obtain ⟨b,vb,fb⟩ := h v vh 1
  refine ⟨a,b,?_,va,vb,fa,fb⟩
  intro e
  exact (by decide : (some (0 : Fin 2))≠some 1) (fa.symm.trans (e.symm ▸ fb))

private theorem endpoints_not_empty {n : ℕ} (hn : 2≤n) {f : Fin n→Option (Fin 2)}
    (h : Feasible (pathGraph n) f) {v : Fin n} (e : v.val=0 ∨ v.val=n-1) :
    f v≠none := by
  intro vh
  obtain ⟨a,b,ab,va,vb,_,_⟩ := two_witnesses h vh
  rcases e with e|e
  · have eq : v=⟨0,by omega⟩ := Fin.ext e
    exact ab ((first_neighbor hn a (eq ▸ va.symm)).trans (first_neighbor hn b (eq ▸ vb.symm)).symm)
  · have eq : v=⟨n-1,by omega⟩ := Fin.ext e
    exact ab ((last_neighbor hn a (eq ▸ va.symm)).trans (last_neighbor hn b (eq ▸ vb.symm)).symm)

private theorem omitted_independent {n : ℕ} {f : Fin n→Option (Fin 2)}
    (h : Feasible (pathGraph n) f) {u v : Fin n}
    (fu : f u=none) (fv : f v=none) (uv : (pathGraph n).Adj u v) : False := by
  obtain ⟨a,b,ab,ua,ub,fa,fb⟩ := two_witnesses h fu
  have av : a≠v := fun e=>Option.some_ne_none _ (fa.symm.trans (e.symm ▸ fv))
  have bv : b≠v := fun e=>Option.some_ne_none _ (fb.symm.trans (e.symm ▸ fv))
  have lb : 2<((pathGraph n).neighborFinset u).card :=
    two_lt_card_iff.mpr ⟨a,b,v,((pathGraph n).mem_neighborFinset u a).mpr ua,((pathGraph n).mem_neighborFinset u b).mpr ub,
      ((pathGraph n).mem_neighborFinset u v).mpr uv,ab,av,bv⟩
  rw [card_neighborFinset_eq_degree] at lb
  exact (not_lt_of_ge (neighbors_cap u)) lb

theorem lower {n : ℕ} (hn : 2≤n) {f : Fin n→Option (Fin 2)}
    (h : Feasible (pathGraph n) f) : n/2+1≤ColorWeight f := by
  let U := (univ : Finset (Fin n)).filter (fun v=>f v=none)
  have ix (v : U) : 0<v.val.val ∧ v.val.val+1<n := by
    have z := (mem_filter.mp v.prop).2
    have p : v.val.val≠0 := fun e=>endpoints_not_empty hn h (.inl e) z
    have q : v.val.val≠n-1 := fun e=>endpoints_not_empty hn h (.inr e) z
    have w := v.val.isLt
    omega
  let q (v : U) : Fin ((n-1)/2) :=
    ⟨(v.val.val-1)/2,by have := ix v; omega⟩
  have inj : Function.Injective q := by
    intro a b eq
    by_contra ne
    have neq : a.val.val≠b.val.val := fun h=>ne (Subtype.ext (Fin.ext h))
    have e := congrArg Fin.val eq
    change (a.val.val-1)/2=(b.val.val-1)/2 at e
    have ai := ix a
    have bi := ix b
    have edge : (pathGraph n).Adj a.val b.val := pathGraph_adj.mpr (by omega)
    exact omitted_independent h (mem_filter.mp a.prop).2 (mem_filter.mp b.prop).2 edge
  have bound := Fintype.card_le_of_injective q inj
  rw [Fintype.card_coe,Fintype.card_fin] at bound
  have eq : (univ : Finset (Fin n)).filter (fun v=>f v≠none)=univ\U := by
    ext v
    simp [U]
  rw [ColorWeight,eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem exact_path (n : ℕ) (hn : 2≤n) : singleRainbowNumber (pathGraph n) 2=n/2+1 := by
  have u : singleRainbowNumber (pathGraph n) 2≤ColorWeight (@code n) :=
    Nat.sInf_le ⟨code,code_valid n,rfl⟩
  apply le_antisymm (u.trans (code_size n))
  have ex : {w : ℕ | ∃ c : Fin n→Option (Fin 2),Feasible (pathGraph n) c ∧ ColorWeight c=w}.Nonempty :=
    ⟨_,code,code_valid n,rfl⟩
  obtain ⟨f,hf,fc⟩ := Nat.sInf_mem ex
  change ColorWeight f=singleRainbowNumber (pathGraph n) 2 at fc
  exact fc ▸ lower hn hf

private theorem rainbow_transport {V W : Type*} [Fintype V] [Fintype W] {k : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (F : G ≃g H) {f : V→Option (Fin k)} (h : Feasible G f) :
    Feasible H (f ∘ F.symm) ∧ ColorWeight (f ∘ F.symm)=ColorWeight f := by
  constructor
  · intro v hv i
    obtain ⟨u,uv,fu⟩ := h (F.symm v) hv i
    have a := F.map_rel_iff.mpr uv
    have eq : F (F.symm v)=v := F.toEquiv.apply_symm_apply v
    rw [eq] at a
    exact ⟨F u,a,by simpa only [Function.comp_apply,F.symm_apply_apply] using fu⟩
  · unfold ColorWeight
    apply Finset.card_bij (fun v _=>F.symm v)
    · intro v vh
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp vh).2⟩
    · intro a _ b _ e
      exact F.symm.injective e
    · intro v vm
      exact ⟨F v,by simpa only [mem_filter,mem_univ,true_and,Function.comp_apply,F.symm_apply_apply] using vm,
        F.toEquiv.symm_apply_apply v⟩

theorem rainbow_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (F : G ≃g H) (k : ℕ) :
    singleRainbowNumber G k=singleRainbowNumber H k := by
  classical
  unfold singleRainbowNumber
  congr 1
  ext r
  constructor
  · rintro ⟨f,h,fc⟩
    exact ⟨f ∘ F.symm,(rainbow_transport F h).1,(rainbow_transport F h).2.trans fc⟩
  · rintro ⟨f,h,fc⟩
    exact ⟨f ∘ F,(rainbow_transport F.symm h).1,(rainbow_transport F.symm h).2.trans fc⟩

theorem numbered_equalities {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2≤Fintype.card V) (tr : G.IsTree)
    (cl : ClawFreeTree.ClawFree G) :
    radiusNat G+1=singleRainbowNumber G 2 ∧ singleRainbowNumber G 2-1=matchingNumber G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tr cl
  rw [←rainbow_iso F 2,exact_path _ (by omega),exact_path_radius G (by omega) tr.connected F,
    (exact_path_matching_cover G F).1]
  omega

#print axioms exact_path
#print axioms numbered_equalities
end PathTwoRainbow
