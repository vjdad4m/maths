import OrdinaryForcingPSD
import K33SubdivisionParity

namespace NonplanarForcingSeparation
open SimpleGraph Finset
open AutoGraphForge373 (psd)
open CubicAttachment.PlanarTheorem
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

abbrev V := Fin 51

def heads (a b : V) : Prop :=
  (a.val<40 ∧ a.val+1=b.val) ∨ (a=0 ∧ (b=41 ∨ b=42 ∨ b=45)) ∨
    (a=40 ∧ (b=43 ∨ b=44)) ∨
    (45≤a.val ∧ a.val<48 ∧ 48≤b.val)
instance (a b : V) : Decidable (heads a b) := by unfold heads; infer_instance

def graph : SimpleGraph V where
  Adj a b := heads a b ∨ heads b a
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj :=
  fun a b=>show Decidable (heads a b ∨ heads b a) by infer_instance

private def downRank (v : V) : ℕ :=
  if v.val≤40 then v.val else if v=41 ∨ v=42 ∨ v=45 then 1 else if v=43 ∨ v=44 then 41
  else if v.val≥48 then 2 else 3

private theorem parent_exists : ∀ a : V,a≠0 → ∃ b,graph.Adj a b ∧ downRank b<downRank a := by
  intro a; fin_cases a <;> decide +kernel

theorem connected : graph.Connected := by
  have r (v : V) : graph.Reachable v 0 := by
    induction e : downRank v using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases vv : v=0
      · subst v; exact .rfl
      obtain ⟨w,ed,lo⟩ := parent_exists v vv
      exact ed.reachable.trans (ih _ (e ▸ lo) _ rfl)
  exact ⟨fun a b=>(r a).trans (r b).symm⟩

private def seeds : Finset V := {41,42,43,45,46,47,48,49,50}
private def fireRank (v : V) : ℕ :=
  if v∈seeds then 0 else if v=40 then 1 else if v=44 then 41 else v.val+1
private def fireParent (v : V) : V :=
  if v=0 then 41 else if v=40 then 43 else if v=44 then 40 else ⟨v.val-1,by have h:=v.isLt; omega⟩
private theorem ordinary_step : ∀ a : V,a∉seeds →
    graph.Adj (fireParent a) a ∧ fireRank (fireParent a)<fireRank a ∧
    ∀ b : V,graph.Adj (fireParent a) b → b≠a → fireRank b<fireRank a := by
  intro a; fin_cases a <;> decide +kernel

theorem psd_bound : psd graph≤9 := by
  have forces : CherryForcing.Forces graph seeds := by
    intro X base stable
    have r (v : V) : v∈X := by
      induction e : fireRank v using Nat.strong_induction_on generalizing v with
      | h k ih =>
        by_cases hit : v∈seeds
        · exact base hit
        obtain ⟨ed,lo,rest⟩ := ordinary_step v hit
        apply stable (fireParent v) (ih _ (e ▸ lo) _ rfl) v ed
        exact fun w ew ne=>ih _ (e ▸ rest w ew ne) _ rfl
    exact r
  exact Nat.sInf_le (s:={n | ∃ S : Finset V,n=S.card ∧ AutoGraphForge373.PSDSet graph S})
    ⟨seeds,by decide,OrdinaryForcingPSD.ordinary_to_psd graph seeds forces⟩

private theorem hit_twins {S : Finset V} (force : CherryForcing.Forces graph S) {a b : V}
    (different : a≠b) (twins : ∀ u,u≠a → u≠b → (graph.Adj u a ↔ graph.Adj u b)) :
    a∈S ∨ b∈S := by
  by_contra! absent
  let X : Set V := {x | x≠a ∧ x≠b}
  have sub : (S : Set V)⊆X := fun v hv=>⟨fun e=>absent.1 (e ▸ hv),fun e=>absent.2 (e ▸ hv)⟩
  have stable : CherryForcing.Stable graph X := by
    rintro u ⟨ua,ub⟩ v ed rest
    constructor
    · rintro rfl
      exact (rest b ((twins u ua ub).mp ed) different.symm).2 rfl
    · rintro rfl
      exact (rest a ((twins u ua ub).mpr ed) different).1 rfl
  exact (force X sub stable a).1 rfl

private def spanRank (v : V) : ℕ :=
  if v.val≤40 then v.val+1 else if v=41 ∨ v=42 then 0 else if v=43 ∨ v=44 then 42 else 1
private theorem span_step : ∀ a b : V,graph.Adj a b → spanRank b≤spanRank a+1 := by
  intro a
  fin_cases a <;> decide +kernel

noncomputable def connZero : ℕ :=
  sInf {n | ∃ S : Finset V,CherryForcing.Forces graph S ∧ (graph.induce (S:Set V)).Connected ∧ S.card=n}

theorem conn_zero_lower : 43≤connZero := by
  classical
  let A : Set ℕ := {n | ∃ S : Finset V,CherryForcing.Forces graph S ∧ (graph.induce (S:Set V)).Connected ∧ S.card=n}
  have co : (graph.induce ((univ:Finset V):Set V)).Connected := by
    let f : graph →g graph.induce ((univ:Finset V):Set V) := ⟨fun x=>⟨x,mem_univ _⟩,fun h=>h⟩
    have : Nonempty ↥((univ:Finset V):Set V) := ⟨f 0⟩
    exact ⟨fun a b=>(connected a.val b.val).map f⟩
  obtain ⟨S,force,conn,sz⟩ := Nat.sInf_mem (s:=A)
    ⟨40+11,univ,fun X base _ v=>base (mem_univ v),co,by decide⟩
  have left : (41:V)∈S ∨ (42:V)∈S :=
    hit_twins force (by decide) (by decide +kernel)
  have right : (43:V)∈S ∨ (44:V)∈S :=
    hit_twins force (by decide) (by decide +kernel)
  obtain ⟨a,ma,ar⟩ : ∃ a : V,a∈S ∧ spanRank a=0 :=
    left.elim (fun h=>⟨41,h,rfl⟩) (fun h=>⟨42,h,rfl⟩)
  obtain ⟨b,mb,br⟩ : ∃ b : V,b∈S ∧ spanRank b=42 :=
    right.elim (fun h=>⟨43,h,rfl⟩) (fun h=>⟨44,h,rfl⟩)
  have bound {x y : ↥(S:Set V)} (p : (graph.induce (S:Set V)).Walk x y) :
      spanRank y.val≤spanRank x.val+p.length := by
    induction p with
    | nil => simp
    | @cons x z y ed p ih =>
      have q := span_step x.val z.val ed
      rw [Walk.length_cons]
      omega
  obtain ⟨p,hp⟩ := conn.exists_isPath (⟨a,ma⟩ : ↥(S:Set V)) ⟨b,mb⟩
  have ena := bound p
  have bnd := hp.length_lt
  change spanRank b≤spanRank a+p.length at ena
  change p.length<Fintype.card (↥S) at bnd
  rw [Fintype.card_coe] at bnd
  change S.card=connZero at sz
  omega

private def L (a : Fin 3) : V := ⟨45+a.val,by have h:=a.isLt; omega⟩
private def R (a : Fin 3) : V := ⟨48+a.val,by have h:=a.isLt; omega⟩
private theorem rinj : Function.Injective R := by
  intro a b h
  have eq := congrArg Fin.val h
  dsimp [R] at eq
  exact Fin.ext (by omega)
private theorem linj : Function.Injective L := by
  intro a b h
  have eq := congrArg Fin.val h
  dsimp [L] at eq
  exact Fin.ext (by omega)
private theorem sep (a b : Fin 3) : L a≠R b := by
  intro h
  have eq := congrArg Fin.val h
  have lo := a.isLt
  dsimp [L,R] at eq
  omega

private def obstruction : ParitySegments.K33Subdivision graph where
  left := L
  right := R
  right_inj := rinj
  link i j := [L i,R j]
  head_link := by intro i j; rfl
  tail_link := by intro i j; rfl
  adj_link := by
    intro i j e he
    change e∈[(L i,R j)] at he
    obtain rfl := List.mem_singleton.mp he
    change heads (L i) (R j) ∨ heads (R j) (L i)
    unfold heads
    have l := i.isLt
    have r := j.isLt
    exact Or.inl (Or.inr (Or.inr (Or.inr (by dsimp [L,R]; omega))))
  independent_links := by
    intro i j k l ik jl e he f hf
    change e∈[(L i,R j)] at he
    change f∈[(L k,R l)] at hf
    obtain rfl := List.mem_singleton.mp he
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨fun h=>ik (linj h),sep i l,(sep k j).symm,fun h=>jl (rinj h)⟩

theorem row5408 : graph.Connected ∧ ¬HasIndependentEdgeDrawing graph ∧
    9*psd graph<2*connZero+7 := by
  have a := psd_bound
  have b := conn_zero_lower
  exact ⟨connected,obstruction.no_drawing,by omega⟩

#print axioms row5408
end NonplanarForcingSeparation
