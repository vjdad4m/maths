import FourCliqueTailPSD
import OuterTreeSize

namespace FourCliqueTailOuter
open SimpleGraph MatchingTotal Finset FourCliqueTailPSD
open AutoGraphForge373 (psd)
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open MaximumMatchingAugment.NonplanarRestrainedOrder (Restrained number)
open private chooseMin from OuterTreeSize
set_option maxHeartbeats 6000000

private def tail : Finset V := univ.filter (fun v=>4≤v.val)
private def head : Finset V := univ.filter (fun v=>v.val<4)

private def height (v : V) : ℕ := v.val-3

private theorem height_step {a b : V} (e : graph.Adj a b) :
    height b≤height a+1 := by
  change FourCliqueTailPSD.edge a b at e
  unfold FourCliqueTailPSD.edge at e
  rcases e with ⟨av,bv,_⟩|q|q <;> unfold height <;> omega

private theorem walk_hits {D : Finset V} {u v : ↥({x : V | x∉D} : Set V)}
    (p : (graph.induce {x | x∉D}).Walk u v)
    {t : ℕ} (a : height u.val≤t) (b : t≤height v.val) :
    ∃ z : V,z∉D ∧ height z=t := by
  induction p with
  | @nil u => exact ⟨u.val,u.prop,le_antisymm a b⟩
  | @cons u w v e p ih =>
    by_cases q : height u.val=t
    · exact ⟨u.val,u.prop,q⟩
    · have h : height w.val≤height u.val+1 := height_step e
      exact ih (by omega) b

private theorem tail_limit {D : Finset V} (ok : OuterConnected graph D) :
    (tail\D).card≤2 := by
  classical
  by_contra! h
  obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩ := two_lt_card.mp h
  have sort : ∃ x∈tail\D,∃ y∈tail\D,∃ z∈tail\D,x < y ∧ y < z := by
    rcases lt_or_gt_of_ne ab with l1|l1 <;> rcases lt_or_gt_of_ne ac with l2|l2 <;>
      rcases lt_or_gt_of_ne bc with l3|l3
    all_goals first
      | exact ⟨a,ma,b,mb,c,mc,l1,l3⟩
      | exact ⟨a,ma,c,mc,b,mb,l2,l3⟩
      | exact ⟨b,mb,a,ma,c,mc,l1,l2⟩
      | exact ⟨b,mb,c,mc,a,ma,l3,l2⟩
      | exact ⟨c,mc,a,ma,b,mb,l2,l1⟩
      | exact ⟨c,mc,b,mb,a,ma,l3,l1⟩
  obtain ⟨a',aoff,b',boff,c',coff,l,r⟩ := sort
  let a := a'
  let b := b'
  let c := c'
  have oa : a∉D := (mem_sdiff.mp aoff).2
  have ob : b∉D := (mem_sdiff.mp boff).2
  have oc : c∉D := (mem_sdiff.mp coff).2
  have ah : 4≤a.val := (mem_filter.mp (mem_sdiff.mp aoff).1).2
  have lb : a.val<b.val := l
  have rb : b.val<c.val := r
  have ba : height a≤height b-1 := by unfold height; omega
  have ca : height b-1≤height c := by unfold height; omega
  have bb : height a≤height b+1 := by unfold height; omega
  have cb : height b+1≤height c := by unfold height; omega
  obtain ⟨p⟩ := ok.2 ⟨a,oa⟩ ⟨c,oc⟩
  obtain ⟨x,nx,ex⟩ := walk_hits p ba ca
  obtain ⟨y,ny,ey⟩ := walk_hits p bb cb
  have xl : x.val+1=b.val := by unfold height at ex; omega
  have yl : b.val+1=y.val := by unfold height at ey; omega
  obtain ⟨d,hd,e⟩ := (ok.1 b).resolve_left ob
  change FourCliqueTailPSD.edge b d at e
  unfold FourCliqueTailPSD.edge at e
  rcases e with ⟨bad,_,_⟩|ed|ed
  · omega
  · exact ny ((show y=d from Fin.ext (by omega)) ▸ hd)
  · exact nx ((show x=d from Fin.ext (by omega)) ▸ hd)

theorem outer_lower (valid : ∃ D,OuterConnected graph D) : 34≤outerNumber graph := by
  obtain ⟨D,s,ok⟩ := chooseMin graph valid
  have t := tail_limit ok
  have cover : (univ\D : Finset V)⊆head∪(tail\D) := by
    intro x h
    obtain ⟨_,off⟩ := mem_sdiff.mp h
    by_cases xh : x.val<4
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,xh⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,off⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,show head.card=4 by decide] at size
  have bound := card_le_univ D
  rw [Fintype.card_fin] at bound
  omega

theorem has_outer : ∃ D,OuterConnected graph D := by
  let D := (univ : Finset V).erase 0
  refine ⟨D,?_,?_⟩
  · unfold Dominates
    decide +kernel
  · have eq : {v : V | v∉D}=({0}:Set V) := by ext v; simp [D]
    rw [eq]
    have : Nonempty ↥({0}:Set V) := ⟨⟨0,rfl⟩⟩
    exact Connected.of_subsingleton

theorem rows5444_5446 : graph.Connected ∧ ¬graph.CliqueFree 3 ∧
    9*psd graph≤outerNumber graph+8 := by
  have a := psd_bound
  have b := outer_lower has_outer
  exact ⟨connected,has_triangle,by omega⟩

private theorem restrained_twelve : 12≤number graph := by
  classical
  have ex : {n | ∃ S : Finset V,S.card=n ∧ Restrained graph S}.Nonempty :=
    ⟨_,univ,rfl,fun x no=>(no (mem_univ x)).elim⟩
  obtain ⟨S,sz,restrained⟩ := Nat.sInf_mem ex
  change S.card=number graph at sz
  let C (a : V) := insert a (graph.neighborFinset a) ∩ tail
  have cover : tail⊆S.biUnion C := by
    intro v hv
    by_cases h : v∈S
    · exact mem_biUnion.mpr ⟨v,h,mem_inter.mpr ⟨mem_insert_self _ _,hv⟩⟩
    · obtain ⟨a,ha,e⟩ := (restrained v h).1
      exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr
        ⟨mem_insert_of_mem ((graph.mem_neighborFinset _ _).mpr e.symm),hv⟩⟩
  have cap (a : V) : (C a).card≤3 := by
    change (insert a (graph.neighborFinset a) ∩ tail).card≤3
    fin_cases a <;> decide +kernel
  have lo : 36≤3*S.card := calc
    36 = tail.card := by decide
    _ ≤ (S.biUnion C).card := card_le_card cover
    _ ≤ ∑ a∈S,(C a).card := card_biUnion_le
    _ ≤ ∑ _a∈S,(3:ℕ) := sum_le_sum (fun a _=>cap a)
    _ = _ := by simp [Nat.mul_comm]
  omega

theorem rows5453_5454 : graph.Connected ∧ ¬graph.CliqueFree 3 ∧ 4*psd graph≤number graph := by
  have a := psd_bound
  have b := restrained_twelve
  exact ⟨connected,has_triangle,by omega⟩

#print axioms rows5444_5446
#print axioms rows5453_5454
end FourCliqueTailOuter
