import HeapPowerSeparation

namespace HeapPower
open Finset SimpleGraph
open private walk_to_bound from HeapTree
set_option linter.style.haveILetI false
set_option maxHeartbeats 8000000

private theorem positive (h : ℕ) : 0<(2:ℕ)^h := Nat.pow_pos (by decide)

private def apex (h : ℕ) := root (2^h) (positive h)
private def branch (h : ℕ) (b : Bool) : V (2^h) :=
  atLabel (if b then 3 else 2) (by cases b <;> decide) (by
    have hi := positive h
    cases b <;> simp <;> omega)

private theorem root_path (h : ℕ) (v : V (2^h)) :
    ∃ p : (heap (2^h)).Walk (apex h) v,p.length≤h+1 := by
  have l := label_cap v
  have two : (2:ℕ)^(h+1+1)=4*2^h := by rw [pow_succ,pow_succ]; omega
  exact walk_to_bound (positive h) (h+1) v (by rwa [two])

private theorem route (h : ℕ) (v : V (2^h)) :
    v=apex h ∨ ∃ b : Bool,(heap (2^h)).dist (branch h b) v≤h := by
  obtain ⟨p,len⟩ := root_path h v
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ u _ e tail =>
    have r : label (apex h)=1 := by simp [apex,root]
    have pos := label_pos u
    have n := adj_iff.mp e
    have lu : label u=2 ∨ label u=3 := by omega
    have hlen : tail.length≤h := by rw [Walk.length_cons] at len; omega
    rcases lu with n|n
    · have eq : u=branch h false := label_inj (by simpa [branch] using n)
      exact Or.inr ⟨false,eq ▸ (dist_le tail).trans hlen⟩
    · have eq : u=branch h true := label_inj (by simpa [branch] using n)
      exact Or.inr ⟨true,eq ▸ (dist_le tail).trans hlen⟩

theorem triameter_sharper (h : ℕ) :
    TriangleFreeTriameter.triameter (heap (2^h))≤6*h+4 := by
  let G := heap (2^h)
  have conn := heap_connected (positive h)
  have rootD (v : V (2^h)) : G.dist (apex h) v≤h+1 := by
    obtain ⟨p,k⟩ := root_path h v
    exact (dist_le p).trans k
  have pair (u v : V (2^h)) : G.dist u v≤2*(h+1) := by
    have x := rootD u
    have y := rootD v
    have d := conn.dist_triangle (u:=u) (v:=apex h) (w:=v)
    rw [SimpleGraph.dist_comm (u:=u) (v:=apex h)] at d
    change G.dist u v≤G.dist (apex h) u+G.dist (apex h) v at d
    omega
  have short (u v : V (2^h)) (b : Bool) (x : G.dist (branch h b) u≤h)
      (y : G.dist (branch h b) v≤h) : G.dist u v≤2*h := by
    have z := conn.dist_triangle (u:=u) (v:=branch h b) (w:=v)
    rw [SimpleGraph.dist_comm (u:=u) (v:=branch h b)] at z
    change G.dist u v≤G.dist (branch h b) u+G.dist (branch h b) v at z
    omega
  unfold TriangleFreeTriameter.triameter
  apply Finset.sup_le
  intro a _
  apply Finset.sup_le
  intro b _
  apply Finset.sup_le
  intro c _
  change G.dist a b+G.dist b c+G.dist a c≤6*h+4
  have pab := pair a b
  have pac := pair a c
  have pbc := pair b c
  rcases route h a with aa|⟨u,au⟩
  · subst a
    have x := rootD b
    have y := rootD c
    omega
  rcases route h b with bb|⟨v,bv⟩
  · subst b
    rw [SimpleGraph.dist_comm (u:=a) (v:=apex h)]
    have x := rootD a
    have y := rootD c
    omega
  rcases route h c with cc|⟨w,cw⟩
  · subst c
    rw [SimpleGraph.dist_comm (u:=a) (v:=apex h),SimpleGraph.dist_comm (u:=b) (v:=apex h)]
    have x := rootD a
    have y := rootD b
    omega
  change G.dist (branch h u) a≤h at au
  change G.dist (branch h v) b≤h at bv
  change G.dist (branch h w) c≤h at cw
  by_cases uv : u=v
  · have t := short a b u au (uv.symm ▸ bv)
    omega
  by_cases uw : u=w
  · have t := short a c u au (uw.symm ▸ cw)
    omega
  have vw : v=w := by cases u <;> cases v <;> cases w <;> simp_all
  have t := short b c v bv (vw.symm ▸ cw)
  omega

theorem sixty_three_vertex_counterexample :
    (heap 16).IsTree ∧ (∀ v,(heap 16).degree v≤3) ∧ powerNumber 16=16 ∧
      TriangleFreeTriameter.triameter (heap 16)≤28 ∧
      ¬2*powerNumber 16-2≤TriangleFreeTriameter.triameter (heap 16) := by
  have cap := triameter_sharper 4
  change TriangleFreeTriameter.triameter (heap 16)≤28 at cap
  refine ⟨heap_is_tree (by decide),subcubic 16,power_exact 16,cap,?_⟩
  rw [power_exact]
  omega

#print axioms sixty_three_vertex_counterexample
end HeapPower
