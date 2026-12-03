import ParametricLadderForcing

namespace TwinCappedLadder
open SimpleGraph Finset
open private force_three seed from ParametricLadderForcing
set_option maxHeartbeats 16000000

private theorem hit {n : ℕ} {S : Finset (V n)} (h : Forces S) (a b : V n) (ab : a≠b)
    (twins : ∀ u,u≠a → u≠b → ((G n).Adj u a ↔ (G n).Adj u b)) :
    a∈S ∨ b∈S := by
  by_contra! absent
  let X : Set (V n) := {v | v≠a ∧ v≠b}
  have inc : (S : Set (V n))⊆X := by
    intro v hv
    exact ⟨fun e=>absent.1 (e ▸ hv),fun e=>absent.2 (e ▸ hv)⟩
  have st : Stable X := by
    rintro u ⟨ua,ub⟩ v e w
    constructor
    · rintro rfl
      exact (w b ((twins u ua ub).mp e) ab.symm).2 rfl
    · rintro rfl
      exact (w a ((twins u ua ub).mpr e) ab).1 rfl
  exact (h X inc st a).1 rfl

theorem hit_left {n : ℕ} {S : Finset (V n)} (h : Forces S) :
    leftTwin n false∈S ∨ leftTwin n true∈S := by
  apply hit h
  · intro bad
    have c := congrArg Prod.snd bad
    contradiction
  · intro u f t
    constructor
    · intro e
      have z := ((left_neighbors n false u).mp e.symm).resolve_left t
      exact ((left_neighbors n true u).mpr (Or.inr z)).symm
    · intro e
      have z := ((left_neighbors n true u).mp e.symm).resolve_left f
      exact ((left_neighbors n false u).mpr (Or.inr z)).symm

theorem hit_right {n : ℕ} {S : Finset (V n)} (h : Forces S) :
    rightTwin n false∈S ∨ rightTwin n true∈S := by
  apply hit h
  · intro bad
    have c := congrArg Prod.snd bad
    contradiction
  · intro u f t
    constructor
    · intro e
      have z := ((right_neighbors n false u).mp e.symm).resolve_left t
      exact ((right_neighbors n true u).mpr (Or.inr z)).symm
    · intro e
      have z := ((right_neighbors n true u).mp e.symm).resolve_left f
      exact ((right_neighbors n false u).mpr (Or.inr z)).symm

private theorem walk_step {n : ℕ} {S : Finset (V n)} {u v : S}
    (w : ((G n).induce (S : Set (V n))).Walk u v) :
    v.val.1.val≤u.val.1.val+w.length := by
  induction w with
  | nil => simp
  | @cons u z v e _ ih =>
    have l : z.val.1.val≤u.val.1.val+1 := level_step _ _ e
    rw [Walk.length_cons]
    omega

theorem conn_seed_lower {n : ℕ} {S : Finset (V n)} (h : Forces S)
    (c : ((G n).induce (S : Set (V n))).Connected) : n+4≤S.card := by
  obtain ⟨u,uz⟩ : ∃ u : S,u.val.1.val=0 := by
    rcases hit_left h with e|e
    · exact ⟨⟨leftTwin n false,e⟩,rfl⟩
    · exact ⟨⟨leftTwin n true,e⟩,rfl⟩
  obtain ⟨v,vz⟩ : ∃ v : S,v.val.1.val=n+3 := by
    rcases hit_right h with e|e
    · exact ⟨⟨rightTwin n false,e⟩,rfl⟩
    · exact ⟨⟨rightTwin n true,e⟩,rfl⟩
  obtain ⟨w⟩ := c u v
  let q := w.toPath
  have he := walk_step q.val
  rw [uz,vz] at he
  have card := q.prop.length_lt
  change q.val.length<Fintype.card S at card
  rw [Fintype.card_coe] at card
  omega

theorem conn_lower (n : ℕ) : n+4≤connZero n := by
  let U : Finset (V n) := univ
  let A : Set ℕ := {k | ∃ S : Finset (V n),Forces S ∧ ((G n).induce (S : Set (V n))).Connected ∧ S.card=k}
  have good : Forces U := fun X inc _ v=>inc (mem_univ v)
  have c : ((G n).induce (U : Set (V n))).Connected := by
    let f : G n→g (G n).induce (U : Set (V n)) :=
      ⟨fun v=>⟨v,mem_univ v⟩,fun h=>h⟩
    let : Nonempty U := ⟨f (leftTwin n false)⟩
    exact ⟨fun a b=>((connected n) a.val b.val).map f⟩
  obtain ⟨S,sf,sc,sz⟩ := Nat.sInf_mem (show A.Nonempty from ⟨U.card,U,good,c,rfl⟩)
  change S.card=connZero n at sz
  rw [←sz]
  exact conn_seed_lower sf sc

private def trackMap (n : ℕ) : Fin (n+4) ↪ V n :=
  ⟨fun i=>(i,false),fun _ _ e=>congrArg Prod.fst e⟩
private def track (n : ℕ) : Finset (V n) := univ.map (trackMap n)

private theorem onTrack (n : ℕ) (i : Fin (n+4)) : (i,false)∈track n :=
  mem_map.mpr ⟨i,mem_univ i,rfl⟩

private theorem track_connected (n : ℕ) : ((G n).induce (track n : Set (V n))).Connected := by
  let S := track n
  let J := (G n).induce (S : Set (V n))
  let f : pathGraph (n+4)→g J :=
    ⟨fun i=>⟨(i,false),onTrack n i⟩,fun e=>by
      rcases pathGraph_adj.mp e with e|e
      · exact Or.inr (Or.inl ⟨e,Or.inr (Or.inr rfl)⟩)
      · exact Or.inr (Or.inr ⟨e,Or.inr (Or.inr rfl)⟩)⟩
  let : Nonempty S := ⟨f 0⟩
  have all (x : S) : f x.val.1=x := by
    obtain ⟨i,_,eq⟩ := mem_map.mp x.prop
    change (i,false)=x.val at eq
    apply Subtype.ext
    change (x.val.1,false)=x.val
    rw [←eq]
  exact ⟨fun x y=>by
    have q := (pathGraph_preconnected (n+4) x.val.1 y.val.1).map f
    rw [all x,all y] at q
    exact q⟩

private theorem track_forces (n : ℕ) (p : 0<n) : Forces (track n) := by
  intro X inc st
  have near : leftPort n false∈X := inc (onTrack n _)
  have lf : leftTwin n false∈X := inc (onTrack n _)
  have mid : vertex n 2 (by omega) false∈X := inc (onTrack n _)
  have lt : leftTwin n true∈X := by
    apply force_three st near lf mid
    intro u
    rw [near_neighbors n p false]
    tauto
  apply seed_forces n p X _ st
  intro u hu
  change u∈seed n at hu
  simp only [seed,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact lf
  · exact lt
  · exact near
  · exact inc (onTrack n _)

theorem connected_exact (n : ℕ) (p : 0<n) : connZero n=n+4 := by
  apply le_antisymm _ (conn_lower n)
  apply Nat.sInf_le
  exact ⟨track n,track_forces n p,track_connected n,by simp [track]⟩

theorem unbounded (M : ℕ) :
    ∃ n,0<n ∧ (G n).Connected ∧ (∀ v,(G n).degree v=3) ∧
      M<connZero n ∧ zero n≤4 ∧ total n≤5 ∧ power n≤2 := by
  have p : 0<M+1 := by omega
  refine ⟨M+1,p,connected _,cubic _ p,?_,zero_upper _ p,total_upper _ p,power_upper _ p⟩
  rw [connected_exact _ p]
  omega

#print axioms connected_exact
#print axioms unbounded
end TwinCappedLadder
