import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A Rayleigh quotient comparison between algebraic connectivity and
harmonic index. The test vector is the orthogonal projection of a coordinate
vector onto the mean-zero hyperplane. -/
namespace SpectralHarmonic
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def normSq (x : V→ℝ) : ℝ := ∑ v, (x v)^2
noncomputable def energy (x : V→ℝ) : ℝ :=
  (∑ u,∑ v∈G.neighborFinset u,(x u-x v)^2)/2
noncomputable def harmonic : ℝ :=
  ∑ u,∑ v∈G.neighborFinset u,1/((G.degree u:ℝ)+G.degree v)

def RayleighSet : Set ℝ :=
  {r | ∃ x : V→ℝ, (∑ v,x v)=0 ∧ 0<normSq x ∧ r=energy G x/normSq x}

/-- Variational definition of the second-smallest Laplacian eigenvalue,
valid also for disconnected graphs. -/
noncomputable def algebraicConnectivity : ℝ := sInf (RayleighSet G)

omit [DecidableEq V] in
private theorem energy_nonneg (x : V→ℝ) : 0≤energy G x := by
  apply div_nonneg
  · exact sum_nonneg fun u _ => sum_nonneg fun v _=>sq_nonneg _
  · norm_num

omit [DecidableEq V] in
private theorem bdd_rayleigh : BddBelow (RayleighSet G) := by
  refine ⟨0,?_⟩
  rintro r ⟨x,_,h,rfl⟩
  exact div_nonneg (energy_nonneg G x) h.le

private def delta (a : V) (x : V) : ℝ := if x=a then 1 else 0
private lemma delta_sum (a : V) : (∑ x,delta a x)=1 := by simp [delta]
omit [Fintype V] in
private lemma delta_sq (a x : V) : delta a x^2=delta a x := by
  unfold delta
  split <;> norm_num

private noncomputable def probe (a : V) (x : V) : ℝ :=
  delta a x - 1/(Fintype.card V:ℝ)

private theorem probe_sum (a : V) (hn : (Fintype.card V:ℝ)≠0) : ∑ v,probe a v=0 := by
  unfold probe
  rw [sum_sub_distrib,delta_sum,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

private theorem probe_norm (a : V) (hn : (Fintype.card V:ℝ)≠0) :
    normSq (probe a) = (Fintype.card V-1 : ℝ)/(Fintype.card V:ℝ) := by
  let c : ℝ := 1/(Fintype.card V:ℝ)
  have E (v : V) : probe a v ^ 2 = delta a v - (2*c)*delta a v + c^2 := by
    change (delta a v-c)^2=_
    have d := delta_sq a v
    nlinarith
  unfold normSq
  simp only [E,sum_add_distrib,sum_sub_distrib,← mul_sum,delta_sum,mul_one,sum_const,
    card_univ,nsmul_eq_mul]
  dsimp [c]
  field_simp
  ring

omit [DecidableEq V] in
private theorem neighbors_to_univ (a : V) : G.neighborFinset a = univ.filter (G.Adj a) := by
  ext x
  simp [G.mem_neighborFinset]

omit [DecidableEq V] in
private theorem column_indicator (a : V) : (∑ u,if G.Adj u a then (1:ℝ) else 0) = G.degree a := by
  calc
    _ = ∑ u,if G.Adj a u then (1:ℝ) else 0 :=
      sum_congr rfl fun u _=>by
        by_cases h : G.Adj u a
        · simp [h,h.symm]
        · have e : ¬G.Adj a u := fun e=>h e.symm
          simp [h,e]
    _ = (G.degree a:ℝ) := by
      rw [←sum_filter,←neighbors_to_univ,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,mul_one]

private theorem probe_row (a u : V) :
    (∑ v∈G.neighborFinset u,(probe a u-probe a v)^2) =
       if u=a then (G.degree a:ℝ) else if G.Adj u a then 1 else 0 := by
  have E (v : V) : (probe a u-probe a v)^2 = (delta a u-delta a v)^2 := by
    unfold probe; ring
  simp only [E]
  by_cases hu : u=a
  · subst u
    rw [if_pos rfl]
    have h : ∀ v∈G.neighborFinset a,(delta a a-delta a v)^2=(1:ℝ) := by
      intro v hv
      have hh := ((G.mem_neighborFinset a v).mp hv).ne.symm
      simp [delta,hh]
    rw [sum_congr rfl h,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,mul_one]
  · rw [if_neg hu]
    have h : ∀ v∈G.neighborFinset u,(delta a u-delta a v)^2=if v=a then (1:ℝ) else 0 := by
      intro v _
      by_cases hv : v=a <;> simp [delta,hu,hv]
    rw [sum_congr rfl h]
    simp [G.mem_neighborFinset]

private theorem probe_energy (a : V) :
    energy G (probe a) = (G.degree a:ℝ) := by
  unfold energy
  simp only [probe_row]
  have E (u : V) :
      (if u=a then (G.degree a:ℝ) else if G.Adj u a then 1 else 0) =
      (if u=a then (G.degree a:ℝ) else 0) + (if G.Adj u a then 1 else 0) := by
    by_cases h : u=a
    · subst u; simp
    · simp [h]
  simp only [E,sum_add_distrib,sum_ite_eq',mem_univ,if_true,column_indicator]
  ring

theorem single_vertex_bound (hn : 2≤Fintype.card V) (a : V) :
    algebraicConnectivity G ≤
      (Fintype.card V:ℝ)*G.degree a/((Fintype.card V:ℝ)-1) := by
  have hnR : (2:ℝ)≤Fintype.card V := by exact_mod_cast hn
  have hn0 : (Fintype.card V:ℝ)≠0 := by linarith
  have hp : 0<normSq (probe a) := by
    rw [probe_norm a hn0]
    apply div_pos <;> linarith
  have hm : energy G (probe a)/normSq (probe a) ∈ RayleighSet G :=
    ⟨probe a,probe_sum a hn0,hp,rfl⟩
  have H := csInf_le (bdd_rayleigh G) hm
  rw [probe_energy G,probe_norm a hn0] at H
  have E : (G.degree a:ℝ)/(((Fintype.card V:ℝ)-1)/(Fintype.card V:ℝ)) =
      (Fintype.card V:ℝ)*G.degree a/((Fintype.card V:ℝ)-1) := by rw [div_div_eq_mul_div,mul_comm]
  exact E ▸ H

theorem connectivity_le_degree (hn : 2≤Fintype.card V) (a : V) :
    algebraicConnectivity G/2 ≤ (G.degree a:ℝ) := by
  have h := single_vertex_bound G hn a
  have hnR : (2:ℝ)≤Fintype.card V := by exact_mod_cast hn
  have e : (Fintype.card V:ℝ)*G.degree a/((Fintype.card V:ℝ)-1) ≤ 2*G.degree a := by
    apply (div_le_iff₀ (by linarith : 0 < (Fintype.card V:ℝ)-1)).mpr
    nlinarith only [mul_nonneg (show (0:ℝ)≤G.degree a by positivity) (show (0:ℝ)≤Fintype.card V-2 by linarith)]
  linarith [h.trans e]


omit [DecidableEq V] in
theorem harmonic_degree_bound (hn : 2≤Fintype.card V) :
    (∑ u,(G.degree u:ℝ))/(2*((Fintype.card V:ℝ)-1)) ≤ harmonic G := by
  have hnR : (2:ℝ)≤Fintype.card V := by exact_mod_cast hn
  have hd (a : V) : (G.degree a:ℝ) ≤ (Fintype.card V:ℝ)-1 := by
    have H := G.degree_lt_card_verts a
    have K : (G.degree a:ℝ)+1 ≤ Fintype.card V := by exact_mod_cast H
    linarith
  calc
    _ = ∑ u,∑ _v ∈ G.neighborFinset u, 1/(2*((Fintype.card V:ℝ)-1)) := by
      simp only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,← sum_mul]
      ring
    _ ≤ harmonic G := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v hv
      have ep : 0 < G.degree u := by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨v,hv⟩
      have dn : (0:ℝ) < (G.degree u:ℝ) := by exact_mod_cast ep
      have dv : (0:ℝ) ≤ G.degree v := by positivity
      exact one_div_le_one_div_of_le (by linarith) (by linarith [hd u,hd v])

theorem normalized_1144 (hn : 2≤Fintype.card V) :
    algebraicConnectivity G/2 ≤ harmonic G := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a,ha⟩ := G.exists_minimal_degree_vertex
  have hnR : (2:ℝ)≤Fintype.card V := by exact_mod_cast hn
  have H := single_vertex_bound G hn a
  have d : (Fintype.card V:ℝ)*G.degree a ≤ ∑ u,(G.degree u:ℝ) := by
    have hh : ∀ u,(G.degree a:ℝ) ≤ G.degree u := by
      intro u
      exact_mod_cast (ha.symm.trans_le (G.minDegree_le_degree u))
    calc
      _ = ∑ _u : V,(G.degree a:ℝ) := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun u _=>hh u
  have ratio : (Fintype.card V:ℝ)*G.degree a/((Fintype.card V:ℝ)-1) ≤
      (∑ u,(G.degree u:ℝ))/((Fintype.card V:ℝ)-1) :=
    div_le_div_of_nonneg_right d (by linarith)
  have e : (∑ u,(G.degree u:ℝ))/((Fintype.card V:ℝ)-1)/2 =
      (∑ u,(G.degree u:ℝ))/(2*((Fintype.card V:ℝ)-1)) := by
    rw [div_div]
    ring
  calc
    _ ≤ (∑ u,(G.degree u:ℝ))/((Fintype.card V:ℝ)-1)/2 :=
      div_le_div_of_nonneg_right (H.trans ratio) (by norm_num)
    _ = _ := e
    _ ≤ _ := harmonic_degree_bound G hn

omit [DecidableEq V] in
private theorem weighted_column (f : V→ℝ) :
    (∑ u,∑ v∈G.neighborFinset u, f v) = ∑ v,(G.degree v:ℝ)*f v := by
  simp_rw [neighbors_to_univ G,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  calc
    _ = ∑ u,(if G.Adj u v then (1:ℝ) else 0)*f v := by
      apply sum_congr rfl
      intro u _
      by_cases h : G.Adj u v <;> simp [h]
    _ = _ := by rw [←sum_mul,column_indicator G]

omit [DecidableEq V] in
theorem energy_degree_upper (x : V→ℝ) :
    energy G x ≤ 2*(∑ v,(G.degree v:ℝ)*(x v)^2) := by
  have h : (∑ u,∑ v∈G.neighborFinset u,(x u-x v)^2) ≤
      (∑ u,∑ v∈G.neighborFinset u,(2*(x u)^2+2*(x v)^2)) := by
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    nlinarith only [sq_nonneg (x u+x v)]
  have he : (∑ u,∑ v∈G.neighborFinset u,(2*(x u)^2+2*(x v)^2)) =
      4*(∑ v,(G.degree v:ℝ)*(x v)^2) := by
    simp only [sum_add_distrib,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,
      weighted_column G]
    simp_rw [show ∀ u : V, (G.degree u:ℝ)*(2*(x u)^2) = 2*((G.degree u:ℝ)*(x u)^2) by
      intro u; ring, ←mul_sum]
    ring
  rw [he] at h
  unfold energy
  linarith

omit [DecidableEq V] in
def AllRays : Set ℝ := {r | ∃ x : V→ℝ, 0<normSq x ∧ r=energy G x/normSq x}

omit [DecidableEq V] in
noncomputable def largestLaplacian : ℝ := sSup (AllRays G)

omit [DecidableEq V] in
theorem normalized_410 [Nonempty V] {d : ℕ} (hreg : ∀ v,G.degree v=d)
    (bip : ∃ c : V→Bool,∀ u v,G.Adj u v → c u≠c v) :
    largestLaplacian G=2*(d:ℝ) := by
  obtain ⟨c,hc⟩ := bip
  let x (v : V) : ℝ := if c v then 1 else -1
  have xp (v : V) : (x v)^2=1 := by cases h : c v <;> norm_num [x,h]
  have np : normSq x = Fintype.card V := by simp [normSq,xp]
  have npos : (0:ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos (α:=V))
  have edge (u v : V) (e : v∈G.neighborFinset u) : (x u-x v)^2=4 := by
    have H := hc u v ((G.mem_neighborFinset _ _).mp e)
    cases h₀ : c u <;> cases h₁ : c v <;> simp_all [x] <;> norm_num
  have en : energy G x = 2*(d:ℝ)*Fintype.card V := by
    unfold energy
    simp only [sum_congr rfl (edge _),sum_const,card_neighborFinset_eq_degree,
      hreg,nsmul_eq_mul,card_univ]
    ring
  have mem : 2*(d:ℝ) ∈ AllRays G := by
    refine ⟨x,by rw [np]; exact npos,?_⟩
    rw [en,np,mul_div_cancel_right₀ _ (ne_of_gt npos)]
  have upper : ∀ r∈AllRays G,r≤2*(d:ℝ) := by
    rintro r ⟨y,hp,rfl⟩
    apply (div_le_iff₀ hp).mpr
    have h := energy_degree_upper G y
    simpa [hreg,←mul_sum,normSq,mul_assoc] using h
  exact le_antisymm (csSup_le ⟨_,mem⟩ upper) (le_csSup ⟨_,upper⟩ mem)

private theorem energy_top (all : ∀ a b, a≠b → G.Adj a b) (x : V→ℝ) (hx : (∑ v,x v)=0) :
    energy G x = (Fintype.card V:ℝ)*normSq x := by
  unfold energy normSq
  have E (u : V) :
      (∑ v ∈ G.neighborFinset u,(x u-x v)^2) =
      ∑ v,(x u-x v)^2 := by
    refine sum_subset (subset_univ _) ?_
    intro v _ hv
    have e : v=u := by
      by_contra he
      apply hv
      exact (G.mem_neighborFinset u v).mpr (all u v (Ne.symm he))
    rw [e]
    ring
  simp only [E]
  have h (u : V) : (∑ v,(x u-x v)^2) =
      (Fintype.card V:ℝ)*(x u)^2+(∑ v,(x v)^2) := by
    simp_rw [show ∀ v, (x u-x v)^2=(x u)^2 - (2*x u)*x v + (x v)^2 by intro v; ring]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,hx,mul_zero,sub_zero,sum_const,card_univ,nsmul_eq_mul]
  simp only [h,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem sharp_complete_connectivity (hn : 2≤Fintype.card V) (all : ∀ a b,a≠b → G.Adj a b) :
    algebraicConnectivity G = (Fintype.card V:ℝ) := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hnR : (2:ℝ)≤Fintype.card V := by exact_mod_cast hn
  have n0 : (Fintype.card V:ℝ)≠0 := by linarith
  have np : 0<normSq (probe a) := by
    rw [probe_norm a n0]
    apply div_pos <;> linarith
  have E : RayleighSet G = {(Fintype.card V:ℝ)} := by
    ext x
    constructor
    · rintro ⟨f,hm,hp,rfl⟩
      rw [Set.mem_singleton_iff,energy_top G all f hm,mul_div_cancel_right₀ _ (ne_of_gt hp)]
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      refine ⟨probe a,probe_sum a n0,np,?_⟩
      rw [energy_top G all _ (probe_sum a n0),mul_div_cancel_right₀ _ (ne_of_gt np)]
  simp [algebraicConnectivity,E]

theorem sharp_complete_harmonic (hn : 2≤Fintype.card V) (all : ∀ a b,a≠b → G.Adj a b) :
    harmonic G = (Fintype.card V:ℝ)/2 := by
  have hc : ∀ a : V,G.degree a=Fintype.card V-1 := by
    intro a
    have e : G.neighborFinset a=univ.erase a := by
      ext b
      rw [G.mem_neighborFinset,mem_erase]
      exact ⟨fun h=>⟨h.ne.symm,mem_univ _⟩,fun h=>all a b h.1.symm⟩
    rw [← card_neighborFinset_eq_degree,e,card_erase_of_mem (mem_univ _),card_univ]
  have e : ((Fintype.card V-1 : ℕ):ℝ)=(Fintype.card V:ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have npos : (0:ℝ)<(Fintype.card V:ℝ)-1 := by
    have d : (2:ℝ)≤Fintype.card V := by exact_mod_cast hn
    linarith
  unfold harmonic
  simp only [hc,e,sum_const,card_neighborFinset_eq_degree,card_univ,nsmul_eq_mul]
  field_simp
  ring

private theorem full_degree_adj {a b : V} (h : G.degree a=Fintype.card V-1)
    (ne : a≠b) : G.Adj a b := by
  have sub : G.neighborFinset a ⊆ (univ : Finset V).erase a := by
    intro x hx
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hx).ne.symm,mem_univ _⟩
  have cc : (G.neighborFinset a).card=((univ : Finset V).erase a).card := by
    rw [card_neighborFinset_eq_degree,h,card_erase_of_mem (mem_univ _),card_univ]
  have e := eq_of_subset_of_card_le sub cc.ge
  exact (G.mem_neighborFinset _ _).mp (e.symm ▸ mem_erase.mpr ⟨ne.symm,mem_univ _⟩)

private theorem bad_edge (he : ∃ a b,G.Adj a b) (hG : G≠⊤) :
    ∃ a b,G.Adj a b ∧ G.degree a < Fintype.card V-1 := by
  by_contra hb
  push Not at hb
  have H (a b : V) (ab : G.Adj a b) : G.degree a=Fintype.card V-1 := by
    have := G.degree_lt_card_verts a
    have := hb a b ab
    omega
  obtain ⟨a,b,ab⟩ := he
  have Ha := H a b ab
  have all (v : V) : G.degree v=Fintype.card V-1 := by
    by_cases v0 : v=a
    · exact v0.symm ▸ Ha
    · exact H v a (full_degree_adj G Ha (Ne.symm v0)).symm
  apply hG
  ext u v
  constructor
  · intro e; exact e.ne
  · intro e; exact full_degree_adj G (all u) e

omit [DecidableEq V] in
private theorem edge_denom_pos {u v : V} (hv : v∈G.neighborFinset u) :
    (0:ℝ)<(G.degree u:ℝ)+G.degree v := by
  have ep : 0 < G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨v,hv⟩
  have eu : (0:ℝ)<G.degree u := by exact_mod_cast ep
  have ev : (0:ℝ)≤G.degree v := by positivity
  linarith

theorem harmonic_degree_strict (hn : 2≤Fintype.card V) (he : ∃ a b,G.Adj a b) (hg : G≠⊤) :
    (∑ u,(G.degree u:ℝ))/(2*((Fintype.card V:ℝ)-1)) < harmonic G := by
  have hd (a : V) : (G.degree a:ℝ) ≤ (Fintype.card V:ℝ)-1 := by
    have H := G.degree_lt_card_verts a
    have K : (G.degree a:ℝ)+1 ≤ Fintype.card V := by exact_mod_cast H
    linarith
  obtain ⟨a,b,ab,ha⟩ := bad_edge G he hg
  have haR : (G.degree a:ℝ) < (Fintype.card V:ℝ)-1 := by
    have K : G.degree a+2≤Fintype.card V := by omega
    have hx : (G.degree a:ℝ)+2≤Fintype.card V := by exact_mod_cast K
    linarith
  calc
    _ = ∑ u,∑ _v∈G.neighborFinset u,1/(2*((Fintype.card V:ℝ)-1)) := by
      simp only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,←sum_mul]
      ring
    _ < harmonic G := by
      unfold harmonic
      apply sum_lt_sum
      · intro u _
        apply sum_le_sum
        intro v hv
        exact one_div_le_one_div_of_le (edge_denom_pos G hv) (by linarith [hd u,hd v])
      · refine ⟨a,mem_univ _,?_⟩
        apply sum_lt_sum
        · intro v hv
          exact one_div_le_one_div_of_le (edge_denom_pos G hv) (by linarith [hd a,hd v])
        · have hb := (G.mem_neighborFinset _ _).mpr ab
          exact ⟨b,hb,one_div_lt_one_div_of_lt (edge_denom_pos G hb) (by linarith [haR,hd b])⟩

theorem equality_iff_complete (hn : 2≤Fintype.card V) (he : ∃ a b,G.Adj a b) :
    algebraicConnectivity G/2 = harmonic G ↔ G=⊤ := by
  constructor
  · intro eq
    by_contra hnG
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a,ha⟩ := G.exists_minimal_degree_vertex
    have hnR : (2:ℝ)≤Fintype.card V := by exact_mod_cast hn
    have B := single_vertex_bound G hn a
    have S : (Fintype.card V:ℝ)*G.degree a ≤ ∑ u,(G.degree u:ℝ) := by
      calc
        _ = ∑ _u : V,(G.degree a:ℝ) := by simp [nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun u _=>by exact_mod_cast (ha.symm.trans_le (G.minDegree_le_degree u))
    have R : algebraicConnectivity G/2 ≤
        (∑ u,(G.degree u:ℝ))/(2*((Fintype.card V:ℝ)-1)) := by
      have s := div_le_div_of_nonneg_right S (show 0≤(Fintype.card V:ℝ)-1 by linarith)
      have o := div_le_div_of_nonneg_right (B.trans s) (show (0:ℝ)≤2 by norm_num)
      rw [div_div] at o
      rw [mul_comm 2]
      exact o
    rw [eq] at R
    exact (not_lt_of_ge R) (harmonic_degree_strict G hn he hnG)
  · intro h
    subst G
    have a (u v : V) (ne : u≠v) : (⊤ : SimpleGraph V).Adj u v := ne
    rw [sharp_complete_connectivity _ hn a,sharp_complete_harmonic _ hn a]

#print axioms equality_iff_complete
#print axioms sharp_complete_connectivity
#print axioms sharp_complete_harmonic
#print axioms connectivity_le_degree
#print axioms normalized_1144
#print axioms normalized_410
end SpectralHarmonic
