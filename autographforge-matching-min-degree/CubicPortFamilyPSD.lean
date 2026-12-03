import CubicPortFamily
import CographPSD

namespace MaximumMatchingAugment.CubicPortFamily
open SimpleGraph Finset
open private restr from CographPSD
set_option linter.unusedSimpArgs false

def fort : Fin 3→Finset W := ![{4,5},{2,3,4},{2,3,5}]
private theorem no_all_forts : ∀ a : W,¬(a∈fort 0 ∧ a∈fort 1 ∧ a∈fort 2) := by decide
private theorem fort_away_core : ∀ j a,a∈fort j → a≠0 := by decide
private theorem fort_nonempty : ∀ j,(fort j).Nonempty := by decide

private theorem local_fort (j : Fin 3) (a : W) : ∀ b,
    a∉fort j → b∈fort j → localGraph.Adj a b →
    ∃ c∈fort j,c≠b ∧ localGraph.Adj a c ∧
      (localGraph.Adj b c ∨ ∃ d∈fort j,localGraph.Adj b d ∧ localGraph.Adj d c) := by
  fin_cases j <;> fin_cases a <;> decide

private def inside (i : I k) (j : Fin 3) : Finset (V k) := (fort j).map (atIndex i)

private theorem local_adj_lift (i : I k) {a b : W} (e : localGraph.Adj a b) :
    (graph k).Adj (i,a) (i,b) := Or.inl ⟨rfl,e⟩

private theorem no_force_on_fort (i : I k) (j : Fin 3) {U : Finset (V k)}
    (keep : inside i j⊆U) {parent target : V k}
    (f : CographPSD.CanForce (graph k) U parent target) : target∉inside i j := by
  intro targetIn
  obtain ⟨b,hb,rfl⟩ := mem_map.mp targetIn
  have E : (graph k).Adj parent (i,b) := f.2.2.1
  change MaximumMatchingAugment.CubicPortFamily.E parent (i,b) at E
  have hLoc : parent.1=i ∧ localGraph.Adj parent.2 b := by
    rcases E with a|x
    · exact a
    · exact (fort_away_core j b hb x.2.1).elim
  obtain ⟨p,a⟩ := parent
  change p=i ∧ localGraph.Adj a b at hLoc
  obtain ⟨pi,e⟩ := hLoc
  subst p
  have aNo : a∉fort j := fun m=>f.1 (keep (mem_map_of_mem (atIndex i) m))
  obtain ⟨c,hc,cb,ac,path⟩ := local_fort j a b aNo hb e
  have cU : (i,c)∈U := keep (mem_map_of_mem (atIndex i) hc)
  have bU : (i,b)∈U := keep (mem_map_of_mem (atIndex i) hb)
  have reach : (restr (graph k) U).Reachable (i,b) (i,c) := by
    rcases path with d|⟨d,hd,bd,dc⟩
    · exact (show (restr (graph k) U).Adj (i,b) (i,c) from ⟨bU,cU,local_adj_lift i d⟩).reachable
    · have dU : (i,d)∈U := keep (mem_map_of_mem (atIndex i) hd)
      have e₁ : (restr (graph k) U).Adj (i,b) (i,d) := ⟨bU,dU,local_adj_lift i bd⟩
      have e₂ : (restr (graph k) U).Adj (i,d) (i,c) := ⟨dU,cU,local_adj_lift i dc⟩
      exact e₁.reachable.trans e₂.reachable
  have eq := f.2.2.2 (i,c) cU reach (local_adj_lift i ac)
  exact cb (congrArg (fun x : V k=>x.2) eq)

private theorem trace_hits (i : I k) (j : Fin 3) {U : Finset (V k)}
    (h : CographPSD.Trace (graph k) U) : ¬inside i j⊆U := by
  induction h with
  | done =>
    intro keep
    obtain ⟨a,ma⟩ := fort_nonempty j
    exact notMem_empty _ (keep (mem_map_of_mem (atIndex i) ma))
  | @step U p b f trace ih =>
    intro keep
    apply ih
    intro x hx
    refine mem_erase.mpr ⟨?_,keep hx⟩
    intro r
    exact no_force_on_fort i j keep f (r ▸ hx)

private theorem every_fort_seed {S : Finset (V k)} (trace : CographPSD.Trace (graph k) (univ\S))
    (i : I k) (j : Fin 3) :
    ∃ v∈S,v.1=i ∧ v.2∈fort j := by
  by_contra! h
  apply trace_hits i j trace
  intro v hv
  obtain ⟨a,ma,rfl⟩ := mem_map.mp hv
  exact mem_sdiff.mpr ⟨mem_univ _,fun hv=>h (i,a) hv rfl ma⟩

private theorem two_seeds_at_each {S : Finset (V k)} (trace : CographPSD.Trace (graph k) (univ\S))
    (i : I k) : 2≤(S.filter (fun v=>v.1=i)).card := by
  let T := S.filter (fun v=>v.1=i)
  have h (j : Fin 3) : ∃ v∈T,v.2∈fort j := by
    obtain ⟨v,hv,vi,hj⟩ := every_fort_seed trace i j
    exact ⟨v,mem_filter.mpr ⟨hv,vi⟩,hj⟩
  have pos : 0<T.card := by
    obtain ⟨v,hv,_⟩ := h 0
    exact card_pos.mpr ⟨v,hv⟩
  by_contra! less
  change T.card<2 at less
  obtain ⟨p,eq⟩ := card_eq_one.mp (show T.card=1 by omega)
  have all (j : Fin 3) : p.2∈fort j := by
    obtain ⟨v,hv,hj⟩ := h j
    rw [eq,mem_singleton] at hv
    exact hv ▸ hj
  exact no_all_forts p.2 ⟨all 0,all 1,all 2⟩

theorem psd_lower (k : ℕ) : 2*(k+3)≤CographPSD.psdNumber (graph k) := by
  let A : Set ℕ := {n | ∃ S : Finset (V k),S.card=n ∧ CographPSD.Trace (graph k) (univ\S)}
  have ex : A.Nonempty := ⟨_,univ,rfl,by rw [sdiff_self]; exact .done⟩
  obtain ⟨S,hs,trace⟩ := Nat.sInf_mem (s:=A) ex
  have c := sum_card_fiberwise_eq_card_filter S (univ:Finset (I k)) (fun v=>v.1)
  simp only [mem_univ,filter_true] at c
  have s := sum_le_sum (s:=(univ:Finset (I k))) (f:=fun _=>2)
    (g:=fun i=>(S.filter (fun v=>v.1=i)).card) (fun i _=>two_seeds_at_each trace i)
  rw [c,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at s
  change S.card=CographPSD.psdNumber (graph k) at hs
  rw [←hs]
  simpa only [Nat.cast_id,Nat.mul_comm] using s

theorem row5227_counterexample :
    (graph 2).Connected ∧ (graph 2).IsRegularOfDegree 3 ∧
      3*(graph 2).minDegree<CographPSD.psdNumber (graph 2) := by
  refine ⟨connected 2,cubic 2,?_⟩
  rw [(cubic 2).minDegree_eq]
  have h := psd_lower 2
  omega

#print axioms psd_lower
#print axioms row5227_counterexample
end MaximumMatchingAugment.CubicPortFamily
