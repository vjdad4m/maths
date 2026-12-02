import BurningLegalization
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A maximal packing of closed radius-r balls covers at radius 2r. -/
namespace BallPackingBurning
open Finset SimpleGraph
open scoped ENat Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

noncomputable def ball (r : ℕ) (u : V) : Finset V := univ.filter (fun v=>G.dist u v≤r)

theorem ball_least (conn : G.Connected) {r : ℕ} (size : r+1≤Fintype.card V) (x : V) :
    r+1≤(ball G r x).card := by
  classical
  by_cases all : ∀y,G.dist x y≤r
  · have eq : ball G r x=univ := by ext y; simp [ball,all]
    simpa [eq] using size
  push Not at all
  obtain ⟨y,far⟩ := all
  obtain ⟨p,hp,len⟩ := conn.exists_path_of_dist x y
  let f (i : Fin (r+1)) : ball G r x :=
    ⟨p.getVert i.val,by
      simp only [ball,mem_filter,mem_univ,true_and]
      have d := G.dist_le (p.take i.val)
      rw [Walk.take_length] at d
      have j := i.isLt
      exact d.trans ((min_le_left _ _).trans (by omega))⟩
  have inj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    apply hp.getVert_injOn _ _ (congrArg Subtype.val e)
    · show i.val≤p.length; have H:=i.isLt; omega
    · show j.val≤p.length; have H:=j.isLt; omega
  simpa using Fintype.card_le_of_injective f inj

def Separated (r : ℕ) (S : Finset V) : Prop :=
  ∀ x∈S,∀ y∈S,x≠y → 2*r<G.dist x y

theorem packed_cover (conn : G.Connected) {r : ℕ} (size : r+1≤Fintype.card V) :
    ∃ S : Finset V,S.card*(r+1)≤Fintype.card V ∧
      ∀ v,∃ u∈S,G.dist v u≤2*r := by
  classical
  let F : Finset (Finset V) := univ.filter (Separated G r)
  have non : F.Nonempty := ⟨∅,by simp [F,Separated]⟩
  obtain ⟨S,hS,big⟩ := F.exists_max_image Finset.card non
  have sep : Separated G r S := (mem_filter.mp hS).2
  have D : ∀ x∈S,∀ y∈S,x≠y → Disjoint (ball G r x) (ball G r y) := by
    intro x hx y hy xy
    rw [Finset.disjoint_left]
    intro a aq bq
    have X := (mem_filter.mp aq).2
    have Y := (mem_filter.mp bq).2
    rw [G.dist_comm (u:=y) (v:=a)] at Y
    have T := conn.dist_triangle (u:=x) (v:=a) (w:=y)
    have E := sep x hx y hy xy
    omega
  have total : (∑ p∈S,(ball G r p).card)≤Fintype.card V := by
    rw [←card_biUnion D]
    exact card_le_univ _
  have low : (∑ _p∈S,(r+1))≤∑ p∈S,(ball G r p).card :=
    sum_le_sum (fun p _=>ball_least G conn size p)
  rw [sum_const,smul_eq_mul] at low
  refine ⟨S,low.trans total,?_⟩
  intro v
  by_contra! no
  have out : v∉S := fun hv=>by have Z:=no v hv; simp at Z
  have more : Separated G r (insert v S) := by
    intro x hx y hy xy
    rcases mem_insert.mp hx with e|e <;> rcases mem_insert.mp hy with f|f
    · exact (xy (e.trans f.symm)).elim
    · rw [e]; exact no y f
    · rw [f,G.dist_comm]
      exact no x e
    · exact sep x e y f xy
  have B := big (insert v S) (mem_filter.mpr ⟨mem_univ _,more⟩)
  rw [card_insert_of_notMem out] at B
  omega

theorem burn_from_radius_cover (conn : G.Connected) (S : Finset V) {r : ℕ}
    (cov : ∀ v,∃ u∈S,G.dist v u≤r) :
    BurningUpper.BurnsIn G (S.card+r) := by
  classical
  obtain ⟨base⟩ := conn.nonempty
  let c := S.card
  let e : S ≃ Fin c := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let src (i : Fin (c+r)) : V := if hi : i.val<c then (e.symm ⟨i.val,hi⟩ : V) else base
  refine ⟨src,?_⟩
  intro v
  obtain ⟨u,hu,near⟩ := cov v
  let a : S := ⟨u,hu⟩
  let i := e a
  let j : Fin (c+r) := ⟨i.val,by have := i.isLt; omega⟩
  have hsrc : src j=u := by
    have hh : j.val<c := i.isLt
    simp [src,hh,j,i,a]
  have hlen : r≤c+r-1-j.val := by
    have hi := i.isLt
    change i.val<c at hi
    dsimp [j]
    omega
  refine ⟨j,?_⟩
  rw [hsrc,←(conn v u).coe_dist_eq_edist]
  exact_mod_cast near.trans hlen

theorem packed_burning (conn : G.Connected) {r : ℕ} (size : r+1≤Fintype.card V) :
    BurningForts.legalBurning G≤Fintype.card V/(r+1)+2*r := by
  obtain ⟨S,hs,cov⟩ := packed_cover G conn size
  have plan := burn_from_radius_cover G conn S cov
  obtain ⟨c,lc,f,good,legal⟩ := BurningForts.legalize_edist G conn plan
  have h := Nat.sInf_le (s:={n | ∃ f : Fin n→V,BurningForts.CoverPlan G f ∧ BurningForts.LegalPrefix G f n})
    (m:=c) ⟨f,good,legal⟩
  have bound : S.card≤Fintype.card V/(r+1) := (Nat.le_div_iff_mul_le (by omega)).2 hs
  change BurningForts.legalBurning G≤c at h
  omega

theorem packed_square_order (conn : G.Connected) {t : ℕ}
    (ht : 0<t) (size : Fintype.card V≤t*t) :
    BurningForts.legalBurning G≤3*t := by
  by_cases large : t+1≤Fintype.card V
  · have H := packed_burning G conn large
    have d : Fintype.card V/(t+1)≤t := by
      have Q : t*t≤t*(t+1) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using size.trans Q)
    omega
  · let : Nonempty V := conn.nonempty
    let e := Fintype.equivFin V
    have w : BurningUpper.BurnsIn G (Fintype.card V) := by
      refine ⟨e.symm,fun v=>⟨e v,?_⟩⟩
      simp
    obtain ⟨c,lc,f,good,legal⟩ := BurningForts.legalize_edist G conn w
    have h := Nat.sInf_le (s:={n | ∃ f : Fin n→V,BurningForts.CoverPlan G f ∧ BurningForts.LegalPrefix G f n})
      (m:=c) ⟨f,good,legal⟩
    change BurningForts.legalBurning G≤c at h
    omega

#print axioms packed_square_order
#print axioms packed_burning
end BallPackingBurning
