import CographSpectralMean

namespace MaximumMatchingAugment.CographAverageDegree
open SimpleGraph Finset
set_option maxHeartbeats 1500000

private theorem join_arith (a b d : ℕ) (ap : 0<a) (bp : 0<b)
    (ad : a≤d) (bd : b≤d) :
    (4-(d:ℝ))*((a:ℝ)+(b:ℝ))*((a:ℝ)+(b:ℝ)-1) ≤ 6*(a:ℝ)*(b:ℝ) := by
  by_cases hd : 4≤d
  · have h1 : (0:ℝ)<a := by exact_mod_cast ap
    have h2 : (0:ℝ)<b := by exact_mod_cast bp
    have h3 : (4:ℝ)≤d := by exact_mod_cast hd
    have h4 : 0≤(a:ℝ)+(b:ℝ)-1 := by
      have ha : (1:ℝ)≤a := by exact_mod_cast ap
      linarith
    have l := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h3) (by linarith : 0≤(a:ℝ)+(b:ℝ))) h4
    have r : 0≤6*(a:ℝ)*(b:ℝ) := by positivity
    exact l.trans r
  · have dl : 0<d := by omega
    interval_cases d <;> interval_cases a <;> interval_cases b <;> norm_num at *

theorem mean_bound_of_cograph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n2 : 2≤Fintype.card V)
    (con : G.Connected) (cog : CographSpectrum.IsCograph G) :
    3*CographSpectrum.meanDistance G-2 ≤ (G.maxDegree:ℝ) := by
  classical
  obtain ⟨x⟩ := con.nonempty
  obtain ⟨p,y,hx,hy,cross⟩ := CographResidue1816.join_at G n2 con cog x
  let A := univ.filter p
  let B := (univ : Finset V) \ A
  have xA : x∈A := by simp [A,hx]
  have yB : y∈B := by simp [A,B,hy]
  have ab : A.card+B.card=Fintype.card V := by
    have q := card_sdiff_add_card_eq_card (subset_univ A)
    change B.card+A.card=(univ : Finset V).card at q
    rw [card_univ] at q
    omega
  have join (u : V) (hu : u∈A) (v : V) (hv : v∉A) : G.Adj u v :=
    cross u v (mem_filter.mp hu).2 (fun p=>hv (mem_filter.mpr ⟨mem_univ _,p⟩))
  have aD : A.card≤G.maxDegree := by
    have s : A⊆G.neighborFinset y := by
      intro v hv
      exact (G.mem_neighborFinset _ _).mpr (join _ hv _ (mem_sdiff.mp yB).2).symm
    have h := (card_le_card s).trans
      ((G.card_neighborFinset_eq_degree y).symm ▸ G.degree_le_maxDegree y)
    exact h
  have bD : B.card≤G.maxDegree := by
    have s : B⊆G.neighborFinset x := by
      intro v hv
      exact (G.mem_neighborFinset _ _).mpr (join _ xA _ (mem_sdiff.mp hv).2)
    have h := (card_le_card s).trans
      ((G.card_neighborFinset_eq_degree x).symm ▸ G.degree_le_maxDegree x)
    exact h
  have j := join_arith A.card B.card G.maxDegree (card_pos.mpr ⟨x,xA⟩)
    (card_pos.mpr ⟨y,yB⟩) aD bD
  have ex : (A.card:ℝ)+(B.card:ℝ)=Fintype.card V := by exact_mod_cast ab
  rw [ex] at j
  have deg : 2*(A.card:ℝ)*(B.card:ℝ)≤∑ u,(G.degree u:ℝ) := by
    have e := CographSpectrum.cross_lower_total_degree G A join
    change 2*A.card*B.card≤∑ u,G.degree u at e
    exact_mod_cast e
  have dist := CographSpectrum.distance_sum_bound_of_diameter_two G
    (CographResidue1816.dist_le_two G n2 con cog)
  let n : ℝ := Fintype.card V
  have np : 0<n := by dsimp [n]; exact_mod_cast (show 0<Fintype.card V by omega)
  have nn : 0<n-1 := by
    dsimp [n]
    exact sub_pos.mpr (by exact_mod_cast (show 1<Fintype.card V by omega))
  have denom := mul_pos np nn
  have c : 3*CographSpectrum.orderedDistanceSum G ≤ ((G.maxDegree:ℝ)+2)*(n*(n-1)) := by
    change CographSpectrum.orderedDistanceSum G≤2*n*(n-1)-∑ u,(G.degree u:ℝ) at dist
    change (4-(G.maxDegree:ℝ))*n*(n-1)≤6*(A.card:ℝ)*(B.card:ℝ) at j
    nlinarith only [dist,deg,j]
  unfold CographSpectrum.meanDistance
  change 3*(CographSpectrum.orderedDistanceSum G/(n*(n-1)))-2≤_
  have q : 3*(CographSpectrum.orderedDistanceSum G/(n*(n-1))) ≤ (G.maxDegree:ℝ)+2 := by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ denom).mpr c
  linarith

theorem row5116 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n2 : 2≤Fintype.card V)
    (con : G.Connected) (h : (G.maxDegree:ℝ)<3*CographSpectrum.meanDistance G-2) :
    ¬CographSpectrum.IsCograph G :=
  fun cog=>not_lt_of_ge (mean_bound_of_cograph G n2 con cog) h

#print axioms row5116
end MaximumMatchingAugment.CographAverageDegree
