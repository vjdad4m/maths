import TwoRegularCycleIso
import GeneralCycleMetric
import RegularTwoOuter

/-! AutoGraphForge 1758 and 1759 are the two directions of the same equality. -/
namespace CompleteCycle
open SimpleGraph Finset
set_option maxHeartbeats 8000000

noncomputable def score {V : Type*} (G : SimpleGraph V) (a b c : V) :=
  G.dist a b+G.dist b c+G.dist a c

private theorem ordered_cap {k : ℕ} {a b c : CV k} (ab : a≤b) (bc : b≤c) :
    score (cycleGraph (k+3)) a b c≤k+3 := by
  have ac := ab.trans bc
  have h₁ := dist_ordered a b ab
  have h₂ := dist_ordered b c bc
  have h₃ := dist_ordered a c ac
  change a.val≤b.val at ab
  change b.val≤c.val at bc
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold score
  omega

private theorem score_swap12 {V : Type*} (G : SimpleGraph V) (a b c : V) :
    score G b a c=score G a b c := by
  unfold score
  rw [dist_comm (u:=b) (v:=a)]
  omega

private theorem score_swap23 {V : Type*} (G : SimpleGraph V) (a b c : V) :
    score G a c b=score G a b c := by
  unfold score
  rw [dist_comm (u:=c) (v:=b)]
  omega

theorem cycle_score_bound {k : ℕ} (a b c : CV k) :
    score (cycleGraph (k+3)) a b c≤k+3 := by
  let G := cycleGraph (k+3)
  rcases le_total a b with ab|ba
  · rcases le_total b c with bc|cb
    · exact ordered_cap ab bc
    · rcases le_total a c with ac|ca
      · rw [←score_swap23 G a b c]
        exact ordered_cap ac cb
      · have h := ordered_cap ca ab
        rw [score_swap12 G a c b,score_swap23 G a b c] at h
        exact h
  · rcases le_total a c with ac|ca
    · rw [←score_swap12 G a b c]
      exact ordered_cap ba ac
    · rcases le_total b c with bc|cb
      · have h := ordered_cap bc ca
        rw [score_swap23 G b a c,score_swap12 G a b c] at h
        exact h
      · have h := ordered_cap cb ba
        rw [score_swap12 G b c a,score_swap23 G b a c,score_swap12 G a b c] at h
        exact h

theorem cycle_score_attained (k : ℕ) :
    ∃ a b c : CV k,score (cycleGraph (k+3)) a b c=k+3 := by
  let n := k+3
  let a : CV k := 0
  let b : CV k := ⟨n/3,by dsimp [n]; omega⟩
  let c : CV k := ⟨2*n/3,by dsimp [n]; omega⟩
  have ab : a≤b := by change 0≤n/3; omega
  have bc : b≤c := by change n/3≤2*n/3; omega
  have ac := ab.trans bc
  have d1 := dist_ordered a b ab
  have d2 := dist_ordered b c bc
  have d3 := dist_ordered a c ac
  change (cycleGraph n).dist a b=min (n/3-0) (n-(n/3-0)) at d1
  change (cycleGraph n).dist b c=min (2*n/3-n/3) (n-(2*n/3-n/3)) at d2
  change (cycleGraph n).dist a c=min (2*n/3-0) (n-(2*n/3-0)) at d3
  have lo : 3≤n := by dsimp [n]; omega
  refine ⟨a,b,c,?_⟩
  change (cycleGraph n).dist a b+(cycleGraph n).dist b c+(cycleGraph n).dist a c=n
  omega

noncomputable def triameter {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ a b c,score G a b c=n}

theorem triameter_cycle (k : ℕ) : triameter (cycleGraph (k+3))=k+3 := by
  have ub : BddAbove {n : ℕ | ∃ a b c,score (cycleGraph (k+3)) a b c=n} := by
    refine ⟨k+3,?_⟩
    rintro n ⟨a,b,c,rfl⟩
    exact cycle_score_bound a b c
  have mem : k+3 ∈ {n : ℕ | ∃ a b c,score (cycleGraph (k+3)) a b c=n} := cycle_score_attained k
  refine le_antisymm (csSup_le ⟨_,mem⟩ ?_) (le_csSup ub mem)
  rintro n ⟨a,b,c,rfl⟩
  exact cycle_score_bound a b c

theorem iso_dist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (F : G ≃g H) (a b : V) : H.dist (F a) (F b)=G.dist a b := by
  by_cases r : G.Reachable a b
  · obtain ⟨p,ep⟩ := r.exists_walk_length_eq_dist
    have ge := dist_le (p.map F.toHom)
    change H.dist (F a) (F b)≤(p.map F.toHom).length at ge
    rw [Walk.length_map,ep] at ge
    obtain ⟨q,eq⟩ := (r.map F.toHom).exists_walk_length_eq_dist
    have le := dist_le (q.map F.symm.toHom)
    change G.dist (F.symm (F a)) (F.symm (F b))≤(q.map F.symm.toHom).length at le
    have eq' : q.length=H.dist (F a) (F b) := eq
    rw [F.symm_apply_apply,F.symm_apply_apply,Walk.length_map,eq'] at le
    exact le_antisymm ge le
  · have rH : ¬H.Reachable (F a) (F b) := by
      intro R
      exact r (by simpa using R.map F.symm.toHom)
    have e := dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr r)
    have f := dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr rH)
    exact f.trans e.symm

theorem triameter_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (F : G ≃g H) : triameter G=triameter H := by
  have score_map (a b c : V) : score H (F a) (F b) (F c)=score G a b c := by
    unfold score
    simp only [iso_dist F]
  unfold triameter
  congr 1
  ext n
  constructor
  · rintro ⟨a,b,c,e⟩
    exact ⟨F a,F b,F c,(score_map a b c).trans e⟩
  · rintro ⟨a,b,c,e⟩
    have h := score_map (F.symm a) (F.symm b) (F.symm c)
    simp only [F.apply_symm_apply] at h
    exact ⟨F.symm a,F.symm b,F.symm c,h.symm.trans e⟩

theorem triameter_regular_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (deg : ∀ v,G.degree v=2) : triameter G=Fintype.card V := by
  obtain ⟨k,⟨F⟩⟩ := regular_two_iso G conn deg
  have n := Fintype.card_congr F.toEquiv
  rw [Fintype.card_fin] at n
  exact (triameter_iso F).symm.trans ((triameter_cycle k).trans n)

theorem triameter_outer_eulerian_subcubic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (nt : 2≤Fintype.card V) (even : ∀ v,Even (G.degree v))
    (cap : ∀ v,G.degree v≤3) : triameter G=OuterDiameter.gamma G+2 := by
  obtain ⟨k,⟨F⟩⟩ := nontrivial_eulerian_subcubic_iso G conn nt even cap
  have deg (v : V) : G.degree v=2 := by
    obtain ⟨x,rfl⟩ := F.surjective v
    rw [F.degree_eq,cycleGraph_degree_three_le]
  rw [triameter_regular_two G conn deg,outer_two_exact G conn deg]
  omega

#print axioms triameter_regular_two
#print axioms triameter_outer_eulerian_subcubic
end CompleteCycle
