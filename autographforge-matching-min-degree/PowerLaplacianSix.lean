import SubcubicPowerTwoForcing
import PowerPositiveConsequences
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace PowerLaplacianSix
open Finset Matrix SimpleGraph Module.End
open AutoGraphPowerBurning (power Observed)
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At twice the degree cap, the largest-coordinate
component is regular at the cap and alternates signs on all edges. -/
theorem threshold {D : ℕ} {s : ℝ} (rt : (G.lapMatrix ℝ).charpoly.IsRoot s)
    (hs : 2*(D:ℝ)≤s) (cap : ∀ v,G.degree v≤D) :
    s=2*(D:ℝ) ∧ ∃ x : V→ℝ, ∃ M : ℝ, 0<M ∧ (∃ v,|x v|=M) ∧
      ∀ v, |x v|=M → G.degree v=D ∧ ∀ w,G.Adj v w → x w= -x v := by
  classical
  let L : Module.End ℝ (V→ℝ) := (G.lapMatrix ℝ).toLin'
  have r : L.charpoly.IsRoot s := by simpa only [L,Matrix.charpoly_toLin'] using rt
  obtain ⟨x,hx,nz⟩ := ((hasEigenvalue_iff_isRoot_charpoly L _).mpr r).exists_hasEigenvector
  have act : (G.lapMatrix ℝ).mulVec x=s • x := (mem_eigenspace_iff).mp hx
  have some : ∃ v,x v≠0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨a,ha⟩ := some
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image (univ : Finset V) (fun v=> |x v|) ⟨a,mem_univ _⟩
  let M := |x p|
  have bound (v : V) : |x v| ≤ M := hp v (mem_univ _)
  have pos : 0<M := (abs_pos.mpr ha).trans_le (bound a)
  have equation (v : V) :
      (G.degree v : ℝ)*x v - (∑ w ∈ G.neighborFinset v, x w) = s*x v := by
    have e := congrFun act v
    rw [G.lapMatrix_mulVec_apply] at e
    exact e
  have sign (v : V) (h : |x v|=M) :
      s=2*(D:ℝ) ∧ G.degree v=D ∧ ∀ w,G.Adj v w → x w= -x v := by
    let N := G.neighborFinset v
    let d := G.degree v
    have dcap : (d:ℝ)≤D := by exact_mod_cast cap v
    have sv : 0≤s-d := by linarith
    have cardN : N.card=d := G.card_neighborFinset_eq_degree v
    have xsign : x v=M ∨ x v= -M := by
      by_cases q : 0≤x v
      · exact .inl (by rwa [abs_of_nonneg q] at h)
      · exact .inr (by rw [abs_of_neg (lt_of_not_ge q)] at h; linarith)
    rcases xsign with ep|en
    · have eq : (s-d)*M = -(∑ w∈N,x w) := by
        have q := equation v
        rw [ep] at q
        change (d:ℝ)*M-(∑ w∈N,x w)=s*M at q
        linarith
      have nonnegative (w : V) : 0 ≤ M+x w := by linarith [(abs_le.mp (bound w)).1]
      have es : (∑ w∈N, (M+x w)) = (2*d-s)*M := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul,cardN]
        linarith
      have nonnegSum := Finset.sum_nonneg (s:=N) (fun w _=>nonnegative w)
      have hd : 0≤2*(d:ℝ)-s := by
        rw [es] at nonnegSum
        exact nonneg_of_mul_nonneg_left nonnegSum pos
      have ss : s=2*(D:ℝ) := by linarith
      have dd : d=D := by
        have : (d:ℝ)=D := by linarith
        exact_mod_cast this
      have zeros : ∑ w∈N,(M+x w)=0 := by rw [es,ss,dd]; ring
      refine ⟨ss,dd,fun w adj=>?_⟩
      have zz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _=>nonnegative w)).mp zeros w
        ((G.mem_neighborFinset v w).mpr adj)
      linarith
    · have eq : (s-d)*M = ∑ w∈N,x w := by
        have q := equation v
        rw [en] at q
        change (d:ℝ)*(-M)-(∑ w∈N,x w)=s*(-M) at q
        linarith
      have nonnegative (w : V) : 0 ≤ M-x w := by linarith [(abs_le.mp (bound w)).2]
      have es : (∑ w∈N, (M-x w)) = (2*d-s)*M := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul,cardN]
        linarith
      have nonnegSum := Finset.sum_nonneg (s:=N) (fun w _=>nonnegative w)
      have hd : 0≤2*(d:ℝ)-s := by
        rw [es] at nonnegSum
        exact nonneg_of_mul_nonneg_left nonnegSum pos
      have ss : s=2*(D:ℝ) := by linarith
      have dd : d=D := by
        have : (d:ℝ)=D := by linarith
        exact_mod_cast this
      have zeros : ∑ w∈N,(M-x w)=0 := by rw [es,ss,dd]; ring
      refine ⟨ss,dd,fun w adj=>?_⟩
      have zz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _=>nonnegative w)).mp zeros w
        ((G.mem_neighborFinset v w).mpr adj)
      linarith
  exact ⟨(sign p rfl).1,x,M,pos,⟨p,rfl⟩,fun v h=>(sign v h).2⟩

/-- A bipartite maximum-coordinate component of degree at least three is incompatible
with observing the graph from a single power seed. -/
theorem no_threshold_power [Nonempty V] {D : ℕ} (minD : 3≤D) {s : ℝ} (rt : (G.lapMatrix ℝ).charpoly.IsRoot s)
    (small : (2*(D:ℝ))*(power G:ℝ)≤s) : ¬∀ v,G.degree v≤D := by
  intro cap
  have pos := PowerPositiveConsequences.power_pos G
  have hp : (1:ℝ)≤power G := by exact_mod_cast pos
  have dpos : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have pd : 0<2*(D:ℝ) := by positivity
  have lower : (2*(D:ℝ))*1≤(2*(D:ℝ))*(power G:ℝ) := mul_le_mul_of_nonneg_left hp pd.le
  rw [mul_one] at lower
  obtain ⟨eq,x,M,pm,⟨p,hp'⟩,atPeak⟩ := threshold G rt (lower.trans small) cap
  have one : power G=1 := by
    rw [eq] at small
    have ub : (power G:ℝ) ≤ 1 := le_of_mul_le_mul_left (by simpa only [mul_one] using small) pd
    have e : (power G:ℝ)=1 := le_antisymm ub hp
    exact_mod_cast e
  have ex : {n | ∃ S : Finset V,n=S.card ∧ ∀ v,Observed G S v}.Nonempty :=
    ⟨_,univ,rfl,fun _=>Observed.root (mem_univ _)⟩
  obtain ⟨S,hS,all⟩ := Nat.sInf_mem ex
  change power G=S.card at hS
  obtain ⟨u,hu⟩ := card_eq_one.mp (hS.symm.trans one)
  subst S
  obtain ⟨u',um,re⟩ := SubcubicPowerTwoForcing.reaches_seed G (all p)
  have step {a b : V} (ha : |x a|=M) (e : G.Adj a b) : |x b|=M := by
    rw [(atPeak a ha).2 b e,abs_neg,ha]
  have along {a b : V} (w : G.Walk a b) (ha : |x a|=M) : |x b|=M := by
    induction w with
    | nil => exact ha
    | cons e _ ih => exact ih (step ha e)
  have ap : |x u|=M := by
    have r : u'=u := mem_singleton.mp um
    exact r ▸ along re.some.reverse hp'
  have nonzero : x u≠0 := by
    intro z
    rw [z,abs_zero] at ap
    linarith
  have near (v : V) (obs : Observed G {u} v) : v=u ∨ G.Adj u v := by
    induction obs with
    | @root a h => exact Or.inl (mem_singleton.mp h)
    | @neighbor a b h e =>
      obtain rfl := mem_singleton.mp h
      exact Or.inr e.symm
    | @force v a va obs rest ha ih =>
      rcases ha with rfl|ua
      · exact Or.inr va.symm
      · have xa := (atPeak u ap).2 a ua
        have aa := step ap ua
        have cover : G.neighborFinset a ⊆ ({u,v}:Finset V) := by
          intro w hw
          by_cases eq : w=v
          · exact mem_insert.mpr (.inr (mem_singleton.mpr eq))
          have aw := (G.mem_neighborFinset _ _).mp hw
          rcases ih w aw eq with rfl|uw
          · exact mem_insert_self _ _
          · have xw := (atPeak a aa).2 w aw
            have xu := (atPeak u ap).2 w uw
            exact (nonzero (by linarith)).elim
        have low := card_le_card cover
        rw [G.card_neighborFinset_eq_degree,(atPeak a aa).1] at low
        have high : ({u,v}:Finset V).card≤2 := (card_insert_le _ _)
          |>.trans (by simp)
        omega
  obtain ⟨a,ua⟩ := (G.degree_pos_iff_exists_adj u).mp (by rw [(atPeak u ap).1]; omega)
  have aa := step ap ua
  have cover : G.neighborFinset a ⊆ ({u}:Finset V) := by
    intro w mw
    rcases near w (all w) with eq|uw
    · exact mem_singleton.mpr eq
    · have xaw := (atPeak a aa).2 w ((G.mem_neighborFinset _ _).mp mw)
      have xuw := (atPeak u ap).2 w uw
      have xa := (atPeak u ap).2 a ua
      exact (nonzero (by linarith)).elim
  have low := card_le_card cover
  rw [G.card_neighborFinset_eq_degree,(atPeak a aa).1,card_singleton] at low
  omega

theorem row5511 [Nonempty V] {s : ℝ} (rt : (G.lapMatrix ℝ).charpoly.IsRoot s)
    (small : 6*(power G:ℝ)≤s) : ¬∀ v,G.degree v≤3 :=
  no_threshold_power G (by decide : 3≤3) rt (by norm_num; exact small)

theorem row5510 [Nonempty V] {s : ℝ} (rt : (G.lapMatrix ℝ).charpoly.IsRoot s)
    (small : 6*(power G:ℝ)≤s) : ¬G.IsRegularOfDegree 3 :=
  fun cubic=>row5511 G rt small (fun v=>(cubic v).le)

#print axioms no_threshold_power
#print axioms row5510
#print axioms row5511
#print axioms threshold
end PowerLaplacianSix
