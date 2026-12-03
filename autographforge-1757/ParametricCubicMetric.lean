import ParametricCubicExact

namespace ParametricDiamond
open Finset SimpleGraph
set_option maxHeartbeats 10000000

private theorem near_from_levels {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (conn : G.Connected) (L : Fin (n+1)→ℕ)
    (base : ∀ v,L v=0 → v=0)
    (step : ∀ v,0<L v → ∃ w,G.Adj w v ∧ L w+1=L v) (v : Fin (n+1)) : G.dist 0 v≤L v := by
  have h (d : ℕ) : ∀ v,L v=d → G.dist 0 v≤d := by
    induction d with
    | zero =>
      intro v hv
      rw [base v hv,dist_self]
    | succ d ih =>
      intro v hv
      obtain ⟨w,e,dep⟩ := step v (by omega)
      have t := conn.dist_triangle (u:=0) (v:=w) (w:=v)
      have eq := dist_eq_one_iff_adj.mpr e
      have hh := ih w (by omega)
      omega
  exact h (L v) v rfl

private theorem tile_near (v : Fin 8) : tile.dist 0 v≤tileMark v :=
  near_from_levels tile tile_connected tileMark (by decide +kernel) (by decide +kernel) v
private theorem cap_near (v : Fin 5) : endcap.dist 0 v≤capMark v :=
  near_from_levels endcap cap_connected capMark (by decide +kernel) (by decide +kernel) v

private theorem dist_map_le {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (conn : G.Connected) (F : G →g H) (a b : U) :
    H.dist (F a) (F b)≤G.dist a b := by
  obtain ⟨p,eq⟩ := (conn a b).exists_walk_length_eq_dist
  have h := dist_le (p.map F)
  rwa [Walk.length_map,eq] at h

private theorem arm_near (m : ℕ) (v : Arm m) : (armGraph m).dist (port m) v≤mark m v := by
  induction m with
  | zero => exact cap_near v
  | succ k ih =>
    let J := CubicAttachment.BranchAssembly.join tile (armGraph k) (7:Fin 8) (port k)
    let L : tile →g J := CubicAttachment.BranchAssembly.joinLeft tile (armGraph k) (7:Fin 8) (port k)
    let R : armGraph k →g J := CubicAttachment.BranchAssembly.joinRight tile (armGraph k) (7:Fin 8) (port k)
    rcases v with a|a
    · exact (dist_map_le tile_connected L 0 a).trans (tile_near a)
    · have l : J.dist (L 0) (L 7)≤5 := (dist_map_le tile_connected L 0 7).trans (tile_near 7)
      have jj : J.Connected := arm_connected (k+1)
      have e : J.Adj (L 7) (R (port k)) := ⟨rfl,rfl⟩
      have one := dist_eq_one_iff_adj.mpr e
      have r := (dist_map_le (arm_connected k) R (port k) a).trans (ih a)
      have t := jj.dist_triangle (u:=L 0) (v:=L 7) (w:=R a)
      have w := jj.dist_triangle (u:=L 7) (v:=R (port k)) (w:=R a)
      change J.dist (L 0) (R a)≤6+mark k a
      omega

private theorem mark_cap (m : ℕ) (v : Arm m) : mark m v≤6*m+2 := by
  induction m with
  | zero =>
    have h : ∀ x : Fin 5,capMark x≤2 := by decide +kernel
    exact h v
  | succ k ih =>
    rcases v with a|a
    · have h : ∀ x : Fin 8,tileMark x≤5 := by decide +kernel
      exact (h a).trans (by omega)
    · have h := ih a
      change 6+mark k a≤6*(k+1)+2
      omega

private def hom (m : ℕ) (i : Fin 3) : armGraph m →g hub m := ⟨fun v=>some (i,v),fun e=>⟨rfl,e⟩⟩

private theorem root_cap (m : ℕ) (a : Hub m) : (hub m).dist none a≤6*m+3 := by
  rcases a with _|⟨i,v⟩
  · simp
  · have edge : (hub m).Adj none (some (i,port m)) := rfl
    have one := dist_eq_one_iff_adj.mpr edge
    have path := (dist_map_le (arm_connected m) (hom m i) (port m) v).trans
      ((arm_near m v).trans (mark_cap m v))
    change (hub m).dist (some (i,port m)) (some (i,v))≤6*m+2 at path
    have t := (hub_connected m).dist_triangle (u:=none) (v:=some (i,port m)) (w:=some (i,v))
    omega

theorem triameter_exact (m : ℕ) : TriangleFreeTriameter.triameter (hub m)=36*m+18 := by
  refine le_antisymm ?_ (triameter_lower m)
  have pair (a b : Hub m) : (hub m).dist a b≤12*m+6 := by
    have x := root_cap m a
    have y := root_cap m b
    have t := (hub_connected m).dist_triangle (u:=a) (v:=none) (w:=b)
    rw [SimpleGraph.dist_comm (u:=a) (v:=none)] at t
    omega
  unfold TriangleFreeTriameter.triameter
  apply Finset.sup_le
  intro a _
  apply Finset.sup_le
  intro b _
  apply Finset.sup_le
  intro c _
  have h := pair a b
  have i := pair b c
  have j := pair a c
  omega

#print axioms triameter_exact
end ParametricDiamond
