import DiamondCycleRadius

namespace MaximumMatchingAugment.DiamondCycleFamily
open SimpleGraph Finset
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev W := Fin 12
abbrev V (t : ℕ) := Fin t × W

def localO (a b : W) : Prop :=
  (a.val/4=b.val/4 ∧ a.val<b.val ∧ ¬(a.val%4=0 ∧ b.val%4=1)) ∨
    (a.val%4=1 ∧ b.val%4=0 ∧ a.val/4+1=b.val/4)
instance (a b : W) : Decidable (localO a b) := by unfold localO; infer_instance

def localGraph : SimpleGraph W where
  Adj a b := localO a b ∨ localO b a
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun a h=>by
    rcases h with h|h <;> change localO a a at h <;> unfold localO at h <;>
      rcases h with ⟨_,h,_⟩|⟨h,i,_⟩ <;> omega⟩

instance : DecidableRel localGraph.Adj :=
  fun a b=>show Decidable (localO a b ∨ localO b a) by infer_instance

def next (a : Fin t) : Fin t := ⟨if a.val+1<t then a.val+1 else 0,by have := a.isLt; split <;> omega⟩
def prev (a : Fin t) : Fin t := ⟨if a.val=0 then t-1 else a.val-1,by have := a.isLt; split <;> omega⟩

theorem next_prev (a : Fin t) : next (prev a)=a := by
  apply Fin.ext
  unfold next prev
  dsimp
  have := a.isLt
  split <;> split <;> omega

theorem prev_next (a : Fin t) : prev (next a)=a := by
  apply Fin.ext
  unfold next prev
  dsimp
  have := a.isLt
  split <;> split <;> omega

def O (a b : V t) : Prop :=
  (a.1=b.1 ∧ localO a.2 b.2) ∨ (a.2=9 ∧ b.2=0 ∧ b.1=next a.1)
instance (a b : V t) : Decidable (O a b) := by unfold O; infer_instance

def graph (t : ℕ) : SimpleGraph (V t) where
  Adj a b := O a b ∨ O b a
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun a h=>by
    rcases h with h|h <;> change O a a at h <;>
      rcases h with ⟨_,e⟩|⟨e,f,_⟩
    · exact localGraph.loopless.irrefl a.2 (Or.inl e)
    · exact (by decide : (9:W)≠0) (e.symm.trans f)
    · exact localGraph.loopless.irrefl a.2 (Or.inl e)
    · exact (by decide : (9:W)≠0) (e.symm.trans f)⟩

instance (t : ℕ) : DecidableRel (graph t).Adj :=
  fun a b=>show Decidable (O a b ∨ O b a) by infer_instance

def loc (a : W) : ℕ :=
  3*(a.val/4)+(if a.val%4=0 then 0 else if a.val%4=1 then 2 else 1)

def coord (a : V t) : ℕ := 9*a.1.val+loc a.2
private theorem loc_bound : ∀ a : W,loc a<9 := by decide
theorem coord_bound (a : V t) : coord a<9*t := by
  have h := a.1.isLt
  have l := loc_bound a.2
  unfold coord
  omega

private theorem local_adj_step : ∀ a b : W,localGraph.Adj a b →
    loc a=loc b ∨ loc a+1=loc b ∨ loc b+1=loc a := by decide

private theorem coord_next (a b : V t) (h : O a b) :
    coord a=coord b ∨ coord a+1=coord b ∨ coord b+1=coord a ∨
      (coord a+1=9*t ∧ coord b=0) ∨ (coord b+1=9*t ∧ coord a=0) := by
  rcases h with ⟨g,e⟩|⟨i,j,k⟩
  · have s := local_adj_step a.2 b.2 (Or.inl e)
    simp only [coord,g]
    omega
  · simp only [coord,i,j,show loc (9:W)=8 by decide,show loc (0:W)=0 by decide]
    rw [k]
    unfold next
    dsimp
    have := a.1.isLt
    split <;> omega

private theorem coord_step (a b : V t) (h : (graph t).Adj a b) :
    coord a=coord b ∨ coord a+1=coord b ∨ coord b+1=coord a ∨
      (coord a+1=9*t ∧ coord b=0) ∨ (coord b+1=9*t ∧ coord a=0) := by
  rcases h with h|h
  · exact coord_next a b h
  · have h' := coord_next b a h
    omega

private def locInv : Fin 9 → W := ![0,2,1,4,6,5,8,10,9]
private theorem loc_inv : ∀ x : Fin 9, loc (locInv x)=x.val := by decide

theorem coord_surj {t n : ℕ} (h : n<9*t) : ∃ a : V t,coord a=n := by
  let g : Fin t := ⟨n/9,by omega⟩
  let w : Fin 9 := ⟨n%9,by omega⟩
  refine ⟨(g,locInv w),?_⟩
  rw [coord,loc_inv]
  change 9*(n/9)+n%9=n
  omega

private theorem local_parent_data : ∀ a : W,a≠0 →
    ∃ b,localGraph.Adj a b ∧ loc b<loc a := by decide

private theorem within_zero {t : ℕ} (g : Fin t) (a : W) :
    (graph t).Reachable (g,a) (g,0) := by
  by_cases z : a=0
  · subst a
    exact .rfl
  · obtain ⟨b,e,low⟩ := local_parent_data a z
    have cons : (graph t).Adj (g,a) (g,b) := by
      exact e.elim (fun h=>Or.inl (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inl ⟨rfl,h⟩))
    exact cons.reachable.trans (within_zero g b)
termination_by loc a
decreasing_by exact low

private theorem all_groups {t : ℕ} (g z : Fin t) (hz : z.val=0) :
    (graph t).Reachable (g,0) (z,0) := by
  by_cases e : g=z
  · subst g
    exact .rfl
  · have gp : 0<g.val := by
      by_contra! h
      exact e (Fin.ext (by omega))
    let i : Fin t := prev g
    have val : i.val<g.val := by
      change (if g.val=0 then t-1 else g.val-1)<g.val
      rw [if_neg (by omega)]
      omega
    have edge : (graph t).Adj (i,9) (g,0) := Or.inl (Or.inr ⟨rfl,rfl,(next_prev g).symm⟩)
    exact edge.reachable.symm.trans ((within_zero i 9).trans (all_groups i z hz))
termination_by g.val
decreasing_by exact val

theorem connected (t : ℕ) (pos : 0<t) : (graph t).Connected := by
  let z : Fin t := ⟨0,pos⟩
  let : Nonempty (V t) := ⟨(z,0)⟩
  have reach (a : V t) : (graph t).Reachable a (z,0) :=
    (within_zero a.1 a.2).trans (all_groups a.1 z rfl)
  exact ⟨fun a b=>(reach a).trans (reach b).symm⟩

def cyclicDist (n a b : ℕ) : ℕ :=
  let v := (a-b)+(b-a)
  min v (n-v)

private theorem cyclic_step {n a b c : ℕ} (ha : a<n) (hb : b<n) (hc : c<n)
    (e : b=c ∨ b+1=c ∨ c+1=b ∨ (b+1=n ∧ c=0) ∨ (c+1=n ∧ b=0)) :
    cyclicDist n a c≤cyclicDist n a b+1 := by
  unfold cyclicDist
  simp only [min_def]
  rcases e with e|e|e|e|e <;> split <;> split <;> omega

private theorem walk_coord_bound {t : ℕ} {a b : V t} (p : (graph t).Walk a b) :
    cyclicDist (9*t) (coord a) (coord b)≤p.length := by
  have bound {x y : V t} (q : (graph t).Walk x y) :
      cyclicDist (9*t) (coord a) (coord y) ≤ cyclicDist (9*t) (coord a) (coord x)+q.length := by
    induction q with
    | nil => simp
    | @cons x w y e q ih =>
      have s := cyclic_step (coord_bound a) (coord_bound x) (coord_bound w) (coord_step x w e)
      simp only [Walk.length_cons]
      omega
  simpa [cyclicDist] using bound p

private theorem antipode {n a : ℕ} (h : a<n) :
    ∃ b<n, cyclicDist n a b=n/2 := by
  let b := if a+n/2<n then a+n/2 else a+n/2-n
  refine ⟨b,by dsimp [b]; split <;> omega,?_⟩
  unfold cyclicDist
  simp only [b,min_def]
  split <;> split <;> omega

theorem radius_lower (t : ℕ) (pos : 0<t) : (9*t)/2≤MatchingMetricBase.radius (graph t) := by
  have low (a : V t) : (9*t)/2≤MatchingMetricBase.eccentricity (graph t) a := by
    obtain ⟨b,hb,d⟩ := antipode (coord_bound a)
    obtain ⟨w,eq⟩ := coord_surj hb
    obtain ⟨p,hp⟩ := (connected t pos).exists_walk_length_eq_dist a w
    have dist := walk_coord_bound p
    rw [eq,d,hp] at dist
    exact dist.trans (Finset.le_sup (mem_univ w))
  let : Nonempty (V t) := ⟨(⟨0,pos⟩,0)⟩
  obtain ⟨a,e⟩ := Nat.sInf_mem (Set.range_nonempty (MatchingMetricBase.eccentricity (graph t)))
  change MatchingMetricBase.eccentricity (graph t) a=MatchingMetricBase.radius (graph t) at e
  exact e ▸ low a

#print axioms connected
#print axioms radius_lower
end MaximumMatchingAugment.DiamondCycleFamily
