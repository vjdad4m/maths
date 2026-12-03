import AutoGraphForge373
import K33SubdivisionParity

namespace NonplanarPSDPower
open SimpleGraph Finset
open AutoGraphForge373 (round step WhiteConnected psd PSDSet)
open AutoGraphPowerBurning (Observed power)
open CubicAttachment.PlanarTheorem
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000

abbrev V := Fin 24
abbrev I := Fin 6
def core : Finset V := univ.filter (fun v=>v.val<6)
def center (i : I) : V := ⟨6+3*i.val,by have u:=i.isLt; omega⟩
def leaf (i : I) (b : Bool) : V := ⟨7+3*i.val+b.toNat,by have u:=i.isLt; cases b <;> simp <;> omega⟩
def patch (i : I) : Finset V := {center i,leaf i false,leaf i true}

def orient (a b : V) : Prop :=
  (a.val<6 ∧ b.val<6 ∧ a<b) ∨ (a=0 ∧ ∃ i,b=center i) ∨
    ∃ i,a=center i ∧ (b=leaf i false ∨ b=leaf i true)
instance (a b : V) : Decidable (orient a b) := by unfold orient; infer_instance

def graph : SimpleGraph V where
  Adj a b := orient a b ∨ orient b a
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj :=
  fun a b=>show Decidable (orient a b ∨ orient b a) by infer_instance

private theorem core_size : core.card=6 := by decide
private theorem all_vertices : ∀ v : V,v∈core ∨ (∃ i,v=center i) ∨ ∃ i b,v=leaf i b := by decide +kernel
private theorem patch_disjoint : ∀ i j : I,i≠j→Disjoint (patch i) (patch j) := by decide +kernel
private theorem leaf_neighbor : ∀ i b (v : V),graph.Adj (leaf i b) v ↔ v=center i := by decide +kernel
private theorem leaf_diff (i : I) (b : Bool) : leaf i (!b)≠leaf i b := by
  intro e
  have q := congrArg (fun v : V=>v.val) e
  cases b <;> simp [leaf] at q
private theorem core_center_edge : ∀ i,graph.Adj 0 (center i) := by decide
private theorem outside_center : ∀ i,center i∉core := by decide
private theorem branch_edges : ∀ a b : V,a∉core→b∉core → graph.Adj a b→(a.val-6)/3=(b.val-6)/3 := by decide +kernel
private theorem only_hub_neighbor :
    ∀ i (v : V),v∉core → (v.val-6)/3=((center i).val-6)/3 →
      graph.Adj 0 v → v=center i := by decide +kernel

theorem psd_bound : psd graph≤6 := by
  let W := (graph.induce ((↑core : Set V)ᶜ))
  have same {u v : ↥((↑core : Set V)ᶜ)} (r : W.Reachable u v) :
      (u.val.val-6)/3=(v.val.val-6)/3 := by
    obtain ⟨p⟩ := r
    induction p with
    | nil => rfl
    | @cons a b c e p ih =>
      exact (branch_edges a.val b.val a.prop b.prop e).trans ih
  have centers (i : I) : center i∈round graph core 1 := by
    refine Or.inr ⟨outside_center i,0,(by change (0:V)∈core; decide),core_center_edge i,?_⟩
    intro w e h
    obtain ⟨h0,w0,r⟩ := h
    have rr : W.Reachable ⟨center i,h0⟩ ⟨w,w0⟩ := r
    exact only_hub_neighbor i w w0 (same rr).symm e
  have leaves (i : I) (b : Bool) : leaf i b∈round graph core 2 := by
    by_cases q : leaf i b∈round graph core 1
    · exact .inl q
    refine .inr ⟨q,center i,centers i,((leaf_neighbor i b _).mpr rfl).symm,?_⟩
    intro w _ rel
    obtain ⟨lb,wb,h⟩ := rel
    obtain ⟨p⟩ := h
    cases p with
    | nil => rfl
    | @cons a z w e p =>
      have e' : graph.Adj (leaf i b) z.val := e
      have centerWhite := (leaf_neighbor i b z.val).mp e'
      exact (z.prop (centerWhite.symm ▸ centers i)).elim
  have all (v : V) : v∈round graph core 2 := by
    rcases all_vertices v with h|⟨i,rfl⟩|⟨i,b,rfl⟩
    · exact .inl (.inl h)
    · exact .inl (centers i)
    · exact leaves i b
  exact Nat.sInf_le (s:={n | ∃ S : Finset V,n=S.card ∧ PSDSet graph S}) ⟨core,core_size.symm,2,all⟩

private theorem miss_leaves {S : Finset V} (i : I) (d : Disjoint S (patch i))
    {a : V} (observed : Observed graph S a) : ∀ b : Bool,a≠leaf i b := by
  induction observed with
  | @root a am =>
    intro b eq
    exact disjoint_left.mp d am (eq.symm ▸ (by
      cases b <;> simp [patch] : leaf i b∈patch i))
  | @neighbor a z zm za =>
    intro b eq
    have one := (leaf_neighbor i b z).mp (eq ▸ za)
    exact disjoint_left.mp d zm (one.symm ▸ (by simp [patch] : center i∈patch i))
  | @force a p ap po other ih1 ih2 =>
    intro b eq
    have pc := (leaf_neighbor i b p).mp (eq ▸ ap)
    have edge : graph.Adj p (leaf i (!b)) :=
      ((leaf_neighbor i (!b) p).mpr pc).symm
    have ne : leaf i (!b)≠a := fun q=>leaf_diff i b (q.trans eq)
    exact (ih2 _ edge ne) (!b) rfl

theorem power_lower : 6≤power graph := by
  classical
  have ex : {n | ∃ S : Finset V,n=S.card ∧ ∀ v,Observed graph S v}.Nonempty :=
    ⟨_,univ,rfl,fun _=>Observed.root (mem_univ _)⟩
  obtain ⟨S,eq,h⟩ := Nat.sInf_mem ex
  have hit (i : I) : ∃ v∈S,v∈patch i := by
    by_contra! no
    exact miss_leaves i (disjoint_left.mpr no) (h (leaf i false)) false rfl
  choose z hz zp using hit
  let f (i : I) : S := ⟨z i,hz i⟩
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have eq : z i=z j := congrArg Subtype.val e
    exact disjoint_left.mp (patch_disjoint i j ne) (zp i) (eq.symm ▸ zp j)
  have size := Fintype.card_le_of_injective f inj
  change power graph=S.card at eq
  rwa [Fintype.card_fin,Fintype.card_coe,←eq] at size

private def L (a : Fin 3) : V := ⟨a.val,by have h:=a.isLt; omega⟩
private def R (a : Fin 3) : V := ⟨3+a.val,by have h:=a.isLt; omega⟩

def obstruction : ParitySegments.K33Subdivision graph where
  left := L
  right := R
  right_inj := by intro a b e; have h:=congrArg Fin.val e; dsimp [R] at h; exact Fin.ext (by omega)
  link i j := [L i,R j]
  head_link := by intro i j; rfl
  tail_link := by intro i j; rfl
  adj_link := by
    intro i j e he
    change e∈[(L i,R j)] at he
    obtain rfl := List.mem_singleton.mp he
    have q : ∀ a b : Fin 3,graph.Adj (L a) (R b) := by decide
    exact q i j
  independent_links := by
    intro i j k l ik jl e he f hf
    change e∈[(L i,R j)] at he
    change f∈[(L k,R l)] at hf
    obtain rfl := List.mem_singleton.mp he
    obtain rfl := List.mem_singleton.mp hf
    have linj : Function.Injective L := fun _ _ h=>Fin.ext (congrArg (fun v : V=>v.val) h)
    have rinj : Function.Injective R := by intro a b e; have h:=congrArg Fin.val e; dsimp [R] at h; exact Fin.ext (by omega)
    have sep : ∀ a b : Fin 3,L a≠R b := by decide
    exact ⟨fun h=>ik (linj h),sep i l,(sep k j).symm,fun h=>jl (rinj h)⟩

theorem rows5468_5470 : ¬graph.CliqueFree 4 ∧ ¬HasIndependentEdgeDrawing graph ∧ psd graph≤power graph := by
  refine ⟨?_,obstruction.no_drawing,psd_bound.trans power_lower⟩
  intro no
  let S : Finset V := {0,1,2,3}
  have cl : ∀ u∈S,∀ v∈S,u≠v → graph.Adj u v := by unfold S; decide +kernel
  exact no S ⟨fun u hu v hv e=>cl u hu v hv e,by decide⟩

#print axioms rows5468_5470
end NonplanarPSDPower
