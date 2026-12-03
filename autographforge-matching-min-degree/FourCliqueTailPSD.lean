import OrdinaryForcingPSD
import MatchingTotal
import CliqueTailBurningModel
import SubTotalSlater
import RestrainedOrderBasis
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation

namespace FourCliqueTailPSD
open SimpleGraph MatchingTotal Finset
open AutoGraphForge373 (psd)
open MaximumMatchingAugment.NonplanarRestrainedOrder (Restrained number)
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

abbrev V := Fin 40

def edge (a b : V) : Prop :=
  (a.val<4 ∧ b.val<4 ∧ a≠b) ∨ a.val+1=b.val ∨ b.val+1=a.val
instance (a b : V) : Decidable (edge a b) := by unfold edge; infer_instance

def graph : SimpleGraph V where
  Adj := edge
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel edge)

private def seeds : Finset V := {0,1,2}
private def prev (v : V) : V := ⟨v.val-1,by have h:=v.isLt; omega⟩

private theorem initial : ∀ u : V,graph.Adj 0 u → u≠3 → u∈seeds := by decide
private theorem advance : ∀ v : V,4≤v.val →
    graph.Adj (prev v) v ∧ (prev v).val<v.val ∧ ∀ u : V,graph.Adj (prev v) u → u≠v → u.val<v.val := by
  decide +kernel

theorem connected : graph.Connected := by
  have reach (x : V) : graph.Reachable 0 x := by
    induction e : x.val using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases z : x=0
      · subst x; exact .rfl
      have p : (prev x).val<x.val := by
        have h : x.val≠0 := fun q=>z (Fin.ext q)
        change x.val-1<x.val
        omega
      have a : graph.Adj (prev x) x := by
        change edge (prev x) x
        apply Or.inr ∘ Or.inl
        have h : x.val≠0 := fun q=>z (Fin.ext q)
        change x.val-1+1=x.val
        omega
      exact (ih _ (e ▸ p) _ rfl).trans a.reachable
  exact ⟨fun x y=>(reach x).symm.trans (reach y)⟩

theorem psd_bound : psd graph≤3 := by
  have good : CherryForcing.Forces graph seeds := by
    intro X base stable
    have seed3 : (3:V)∈X :=
      stable 0 (base (by decide)) 3 (by decide)
        (fun w e ne=>base (initial w e ne))
    have go (x : V) : x∈X := by
      induction e : x.val using Nat.strong_induction_on generalizing x with
      | h k ih =>
        by_cases small : x.val<3
        · exact base ((by decide : ∀ v : V,v.val<3→v∈seeds) x small)
        by_cases z : x=3
        · exact z.symm ▸ seed3
        have not3 : x.val≠3 := fun q=>z (Fin.ext q)
        obtain ⟨edge,l,rest⟩ := advance x (by omega)
        apply stable (prev x) (ih _ (e ▸ l) _ rfl) x edge
        intro u uv ne
        exact ih _ (e ▸ rest u uv ne) _ rfl
    exact go
  exact Nat.sInf_le (s:={n | ∃ S : Finset V,n=S.card ∧ AutoGraphForge373.PSDSet graph S})
    ⟨seeds,by decide,OrdinaryForcingPSD.ordinary_to_psd graph seeds good⟩

theorem has_four : ¬graph.CliqueFree 4 := by
  intro no
  let S : Finset V := {0,1,2,3}
  have cl : ∀ u∈S,∀ v∈S,u≠v → graph.Adj u v := by
    unfold S
    decide +kernel
  exact no S ⟨fun u hu v hv ne=>cl u hu v hv ne,by decide⟩

theorem has_triangle : ¬graph.CliqueFree 3 := by
  intro no
  let S : Finset V := {0,1,2}
  have cl : ∀ u∈S,∀ v∈S,u≠v → graph.Adj u v := by
    unfold S
    decide +kernel
  exact no S ⟨fun u hu v hv ne=>cl u hu v hv ne,by decide⟩

theorem not_bipartite : ¬graph.Colorable 2 := by
  rintro ⟨c⟩
  have e01 : c 0≠c 1 := c.valid (by decide)
  have e02 : c 0≠c 2 := c.valid (by decide)
  have e12 : c 1≠c 2 := c.valid (by decide)
  have val (x y : Fin 2) (h : x≠y) : x.val≠y.val := fun e=>h (Fin.ext e)
  have l01 := val _ _ e01
  have l02 := val _ _ e02
  have l12 := val _ _ e12
  have b0 := (c 0).isLt
  have b1 := (c 1).isLt
  have b2 := (c 2).isLt
  omega

private theorem deg_cap : ∀ v : V,graph.degree v≤4 := by
  intro v
  fin_cases v <;> decide +kernel

private theorem dom_bound {S : Finset V} (dom : Dominates graph S) : 8≤S.card := by
  classical
  let C (a : V) := insert a (graph.neighborFinset a)
  have covers : (univ : Finset V)⊆S.biUnion C := by
    intro v _
    rcases dom v with inS|⟨a,ma,e⟩
    · exact mem_biUnion.mpr ⟨v,inS,mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨a,ma,mem_insert_of_mem ((graph.mem_neighborFinset _ _).mpr e.symm)⟩
  have c (a : V) : (C a).card≤5 := by
    have d := deg_cap a
    unfold C
    rw [card_insert_of_notMem (by simp),card_neighborFinset_eq_degree]
    omega
  have r : 40≤5*S.card := calc
    40 = (univ : Finset V).card := by decide
    _ ≤ (S.biUnion C).card := card_le_card covers
    _ ≤ ∑ a∈S,(C a).card := card_biUnion_le
    _ ≤ ∑ _a∈S,(5:ℕ) := sum_le_sum (fun a _=>c a)
    _ = _ := by simp [Nat.mul_comm]
  omega

theorem restrained_lower : 8≤number graph := by
  have ex : {n | ∃ S : Finset V,S.card=n ∧ Restrained graph S}.Nonempty :=
    ⟨_,univ,rfl,fun x no=>(no (mem_univ x)).elim⟩
  obtain ⟨S,sz,restrained⟩ := Nat.sInf_mem ex
  have d : Dominates graph S := by
    intro v
    by_cases inS : v∈S
    · exact .inl inS
    · exact .inr (restrained v inS).1
  change S.card=number graph at sz
  exact sz ▸ dom_bound d

private theorem subtotal_lower : 10≤SubTotalSlater.subTotalNumber graph := by
  have existsSet : {n | ∃ S : Finset V,S.card=n ∧ SubTotalSlater.SubTotalWitness graph S}.Nonempty :=
    ⟨_,univ,rfl,by unfold SubTotalSlater.SubTotalWitness; decide +kernel⟩
  obtain ⟨S,sz,cap⟩ := Nat.sInf_mem existsSet
  change S.card=SubTotalSlater.subTotalNumber graph at sz
  have r : (∑ a∈S,graph.degree a)≤4*S.card := by
    calc _ ≤ ∑ _a∈S,(4:ℕ) := sum_le_sum (fun a _=>deg_cap a)
         _ = _ := by simp [Nat.mul_comm]
  unfold SubTotalSlater.SubTotalWitness at cap
  rw [Fintype.card_fin] at cap
  omega

private def spaced (a : Fin 18) : V := ⟨4+2*a.val,by have h:=a.isLt; omega⟩
noncomputable def cliqueCover := sInf {n : ℕ | graphᶜ.Colorable n}

theorem cover_lower : 18≤cliqueCover := by
  have ex : {n : ℕ | graphᶜ.Colorable n}.Nonempty :=
    ⟨40,⟨Coloring.mk id (fun e=>e.ne)⟩⟩
  obtain ⟨c⟩ := Nat.sInf_mem ex
  have inj : Function.Injective (c ∘ spaced) := by
    intro a b eq
    by_contra ne
    have different : spaced a≠spaced b := fun e=>ne (Fin.ext (by
      have r:=congrArg Fin.val e
      dsimp [spaced] at r
      omega))
    have nonadj : ¬graph.Adj (spaced a) (spaced b) := by
      rintro (h|h|h)
      · have d := h.1
        dsimp [spaced] at d
        omega
      · dsimp [spaced] at h; omega
      · dsimp [spaced] at h; omega
    exact c.valid ((graph.compl_adj _ _).mpr ⟨different,nonadj⟩) eq
  have n := Fintype.card_le_of_injective (c ∘ spaced) inj
  simpa only [Fintype.card_fin,cliqueCover] using n

theorem burning_lower : 7≤CliqueTailBurningModel.burning graph := by
  have ex : {k | CliqueTailBurningModel.Burns graph k}.Nonempty :=
    ⟨40,id,fun v=>⟨v,.nil,by simp⟩⟩
  have bound : 37≤CliqueTailBurningModel.burning graph*CliqueTailBurningModel.burning graph := by
    apply CliqueTailBurningModel.height_bound (G:=graph) (fun v=>v.val-3) _ _ (Nat.sInf_mem ex)
    · rintro a b (h|h|h)
      · obtain ⟨a4,b4,_⟩ := h
        omega
      · omega
      · omega
    · intro i hi
      exact ⟨⟨i+3,by omega⟩,by simp⟩
  by_contra! h
  have small : CliqueTailBurningModel.burning graph≤6 := by omega
  have k := Nat.mul_le_mul small small
  omega

theorem row5401 : graph.Connected ∧ ¬graph.CliqueFree 4 ∧
    5*psd graph<SubTotalSlater.subTotalNumber graph+11 := by
  have a := psd_bound
  have b := subtotal_lower
  exact ⟨connected,has_four,by omega⟩

theorem rows5402_through_5407 :
    graph.Connected ∧ ¬graph.Colorable 2 ∧ ¬graph.CliqueFree 3 ∧ 8*psd graph<cliqueCover+7 := by
  have a := psd_bound
  have b := cover_lower
  exact ⟨connected,not_bipartite,has_triangle,by omega⟩

theorem rows5409_through_5411 : graph.Connected ∧ ¬graph.CliqueFree 3 ∧
    2*psd graph<CliqueTailBurningModel.burning graph := by
  have a := psd_bound
  have b := burning_lower
  exact ⟨connected,has_triangle,by omega⟩

theorem row5412 : graph.Connected ∧ ¬graph.CliqueFree 4 ∧ 2*psd graph<number graph := by
  have a := psd_bound
  have b := restrained_lower
  exact ⟨connected,has_four,by omega⟩

#print axioms row5401
#print axioms rows5402_through_5407
#print axioms rows5409_through_5411
#print axioms row5412
end FourCliqueTailPSD
