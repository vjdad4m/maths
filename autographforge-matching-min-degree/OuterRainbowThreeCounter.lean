import OuterConnectedBasis
import RainbowExtension
import Mathlib.Data.Fintype.Powerset

namespace OuterRainbowThreeCounter
open SimpleGraph MatchingTotal Finset RainbowExtension
open MaximumMatchingAugment.NonplanarOrderRowsFurther
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

abbrev V := Fin 24

def ahead (a b : V) : Prop :=
  (a.val/4=b.val/4 ∧ a.val<b.val ∧ ¬(a.val%4=0 ∧ b.val%4=1)) ∨
    (a.val%4=1 ∧ b.val%4=0 ∧ (a.val/4+1)%6=b.val/4)
instance (a b : V) : Decidable (ahead a b) := by unfold ahead; infer_instance

def graph : SimpleGraph V where
  Adj a b := ahead a b ∨ ahead b a
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj :=
  fun a b=>show Decidable (ahead a b ∨ ahead b a) by infer_instance

theorem cubic : graph.IsRegularOfDegree 3 := by unfold IsRegularOfDegree; decide +kernel

def D : Finset V := univ.filter (fun v=>v.val%4=2)
private theorem size : D.card=6 := by decide
private theorem dom : Dominates graph D := by unfold Dominates; decide
private abbrev R := {v : V // v∉D}
private def J : SimpleGraph R := graph.induce {v | v∉D}
private def rank (v : V) : ℕ := 3*(v.val/4)+(if v.val%4=0 then 0 else if v.val%4=1 then 2 else 1)
private def root : R := ⟨0,by decide⟩
private theorem rightward : ∀ a : V,a∉D→ a=0 ∨
    ∃ b : V,b∉D ∧ graph.Adj a b ∧ rank b<rank a := by decide
private theorem toRoot (a : R) : J.Reachable a root := by
  rcases rightward a.val a.prop with h|⟨b,bd,e,low⟩
  · have eq : a=root := Subtype.ext h
    exact eq.symm ▸ Reachable.rfl
  · exact (show J.Adj a ⟨b,bd⟩ from e).reachable.trans (toRoot ⟨b,bd⟩)
termination_by rank a.val

theorem outer : OuterConnected graph D := by
  refine ⟨dom,?_⟩
  have : Nonempty ↥({v : V | v∉D} : Set V) := ⟨root⟩
  exact ⟨fun a b=>(toRoot a).trans (toRoot b).symm⟩

private def place (i : Fin 3) : Fin 8 ↪ V :=
  ⟨fun a=>⟨8*i.val+a.val,by have u:=i.isLt; have v:=a.isLt; omega⟩,
    fun _ _ h=>Fin.ext (by have q:=congrArg Fin.val h; dsimp at q; omega)⟩

private def block (i : Fin 3) : Finset V :=
  (univ : Finset (Fin 8)).map (place i)

private theorem local_cap (i : Fin 3) :
    ∀ S : Finset (Fin 8), (∀ a∈S,∀ b∈S,¬graph.Adj (place i a) (place i b))→S.card≤3 := by
  fin_cases i <;> decide +kernel

private theorem indep_bound {S : Finset V} (ind : graph.IsIndepSet (S:Set V)) : S.card≤9 := by
  classical
  have c (i : Fin 3) : (S∩block i).card≤3 := by
    let T := (univ : Finset (Fin 8)).filter (fun a=>place i a∈S)
    have eq : T.map (place i)=S∩block i := by
      ext z
      constructor
      · intro h
        obtain ⟨a,ha,e⟩ := mem_map.mp h
        subst z
        exact mem_inter.mpr ⟨(mem_filter.mp ha).2,mem_map_of_mem _ (mem_univ _)⟩
      · intro hz
        obtain ⟨a,_,rfl⟩ := mem_map.mp (mem_inter.mp hz).2
        exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hz).1⟩,rfl⟩
    rw [←eq,card_map]
    apply local_cap i T
    intro a ha b hb e
    exact ind (mem_filter.mp ha).2 (mem_filter.mp hb).2 e.ne e
  have all : S⊆(univ : Finset (Fin 3)).biUnion (fun i=>S∩block i) := by
    intro v hv
    let i : Fin 3 := ⟨v.val/8,by have q:=v.isLt; omega⟩
    let w : Fin 8 := ⟨v.val%8,by omega⟩
    have e : place i w=v := Fin.ext (by change 8*(v.val/8)+v.val%8=v.val; omega)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hv,mem_map.mpr ⟨w,mem_univ _,e⟩⟩⟩
  calc S.card ≤ ((univ : Finset (Fin 3)).biUnion (fun i=>S∩block i)).card := card_le_card all
    _ ≤ ∑ i : Fin 3,(S∩block i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin 3,(3:ℕ) := sum_le_sum (fun i _=>c i)
    _ = 9 := by decide

private theorem blanks_independent (r : V→Option (Fin 3)) (good : Rainbow graph r) :
    graph.IsIndepSet ((univ.filter fun v=>r v=none : Finset V):Set V) := by
  classical
  intro v hv w hw _ e
  have bv := (mem_filter.mp hv).2
  have bw := (mem_filter.mp hw).2
  choose f adj lab using good v bv
  let T := (graph.neighborFinset v).erase w
  let lift (i : Fin 3) : T := ⟨f i,mem_erase.mpr
    ⟨fun h=>by have l := lab i; rw [h,bw] at l; contradiction,
      (graph.mem_neighborFinset _ _).mpr (adj i)⟩⟩
  have inj : Function.Injective lift := by
    intro a b h
    have eq : f a=f b := congrArg Subtype.val h
    exact Option.some.inj ((lab a).symm.trans ((congrArg r eq).trans (lab b)))
  have count := Fintype.card_le_of_injective lift inj
  rw [Fintype.card_fin,Fintype.card_coe] at count
  rw [show T.card=2 by
    unfold T
    rw [card_erase_of_mem ((graph.mem_neighborFinset _ _).mpr e),card_neighborFinset_eq_degree,cubic v]
    ] at count
  omega

theorem rainbow_lower : 15≤rainbowNumber graph 3 := by
  classical
  let t : V→Option (Fin 3) := fun _=>some 0
  have ex : {n | ∃ l : V→Option (Fin 3),Rainbow graph l ∧ weight l=n}.Nonempty :=
    ⟨weight t,t,fun v eq=>(by simp [t] at eq),rfl⟩
  obtain ⟨l,good,eq⟩ := Nat.sInf_mem ex
  change weight l=rainbowNumber graph 3 at eq
  have lb := indep_bound (blanks_independent l good)
  have both := card_filter_add_card_filter_not (s:=univ) (p:=fun v=>l v=none)
  rw [←weight,eq,card_univ,Fintype.card_fin] at both
  omega

theorem row5336_counterexample :
    graph.Connected ∧ graph.IsRegularOfDegree 3 ∧ 2*outerNumber graph+2<rainbowNumber graph 3 := by
  have co : graph.Connected := by
    have : Nonempty V := ⟨0⟩
    refine ⟨fun v w=>?_⟩
    have go (x : V) : graph.Reachable x 0 := by
      by_cases d : x∈D
      · have q : ∀ a∈D,∃ b : V,b∉D ∧ graph.Adj a b := by decide
        obtain ⟨b,bd,e⟩ := q x d
        let embed : J →g graph := ⟨Subtype.val,fun h=>h⟩
        exact e.reachable.trans ((toRoot ⟨b,bd⟩).map embed)
      · let embed : J →g graph := ⟨Subtype.val,fun h=>h⟩
        exact (toRoot ⟨x,d⟩).map embed
    exact (go v).trans (go w).symm
  have ub : outerNumber graph≤6 :=
    Nat.sInf_le (s:={n | ∃ S : Finset V,S.card=n ∧ OuterConnected graph S}) ⟨D,size,outer⟩
  refine ⟨co,cubic,?_⟩
  have l := rainbow_lower
  omega

theorem row5337_counterexample :
    graph.Connected ∧ (∀ v,graph.degree v≤3) ∧ 2*outerNumber graph+2<rainbowNumber graph 3 :=
  ⟨row5336_counterexample.1,fun v=>(cubic v).le,row5336_counterexample.2.2⟩

#print axioms row5336_counterexample
#print axioms row5337_counterexample
end OuterRainbowThreeCounter
