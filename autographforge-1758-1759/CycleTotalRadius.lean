import EulerianSubcubicTriameter

/-! The same cycle reduction proves the radius and diameter comparisons for total domination. -/
namespace CompleteCycle
open Finset SimpleGraph
set_option maxHeartbeats 8000000

def TotalDominates {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v,∃ w∈S,G.Adj v w

noncomputable def totalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V,TotalDominates G S ∧ S.card=n}

noncomputable def radiusNat {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ v,∀ w,G.dist v w≤n}

def totalSet (k : ℕ) : Finset (CV k) := univ.filter (fun v=>v.val%4≤1)

private theorem prev_val {k : ℕ} {v : CV k} (p : 0<v.val) :
    (v-1).val=v.val-1 := by
  have le : (1:CV k)≤v := by change 1≤v.val; omega
  rw [Fin.sub_val_of_le le]
  rfl

private theorem next_val {k : ℕ} (v : CV k) :
    (v+1).val=(v.val+1)%(k+3) := by
  rw [Fin.val_add]
  rfl

theorem total_set_valid (k : ℕ) : TotalDominates (cycleGraph (k+3)) (totalSet k) := by
  intro v
  by_cases H : v.val%4=1 ∨ v.val%4=2
  · have pos : 0<v.val := by omega
    refine ⟨v-1,?_,?_⟩
    · simp only [totalSet,mem_filter,mem_univ,true_and,prev_val pos]
      omega
    · apply cycleGraph_adj.mpr
      left
      simp
  · refine ⟨v+1,?_,?_⟩
    · simp only [totalSet,mem_filter,mem_univ,true_and,next_val]
      have l := v.isLt
      by_cases e : v.val+1<k+3
      · rw [Nat.mod_eq_of_lt e]
        omega
      · have eq : v.val+1=k+3 := by omega
        rw [eq,Nat.mod_self]
        decide
    · apply cycleGraph_adj.mpr
      right
      simp

theorem total_set_small (k : ℕ) : (totalSet k).card≤(k+3)/2+1 := by
  let f (x : ↥(totalSet k)) : Fin ((k+3)/2+1) := ⟨2*(x.val.val/4)+x.val.val%4,by
    have h : x.val.val%4≤1 := (mem_filter.mp x.prop).2
    have l := x.val.isLt
    omega⟩
  have inj : Function.Injective f := by
    intro x y e
    have eN : 2*(x.val.val/4)+x.val.val%4=2*(y.val.val/4)+y.val.val%4 := congrArg Fin.val e
    have mx : x.val.val%4≤1 := (mem_filter.mp x.prop).2
    have my : y.val.val%4≤1 := (mem_filter.mp y.prop).2
    apply Subtype.ext
    apply Fin.ext
    omega
  have sz := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe,Fintype.card_fin] at sz

theorem cyc_dist_half {k : ℕ} (a b : CV k) :
    (cycleGraph (k+3)).dist a b≤(k+3)/2 := by
  rw [cyclic_metric,cyclicDistance,gap]
  have l := (b-a).isLt
  omega

theorem cyc_half_attained {k : ℕ} (a : CV k) :
    ∃ b,(cycleGraph (k+3)).dist a b=(k+3)/2 := by
  let o : CV k := ⟨(k+3)/2,by omega⟩
  refine ⟨o+a,?_⟩
  rw [cyclic_metric,cyclicDistance,add_sub_cancel_right,gap]
  change min ((k+3)/2) (k+3-(k+3)/2)=(k+3)/2
  omega

theorem radius_diameter_regular_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (deg : ∀ v,G.degree v=2) :
    radiusNat G=Fintype.card V/2 ∧ G.diam=Fintype.card V/2 := by
  obtain ⟨k,⟨F⟩⟩ := regular_two_iso G conn deg
  have n := Fintype.card_congr F.toEquiv
  rw [Fintype.card_fin] at n
  have hi (x y : V) : G.dist x y≤Fintype.card V/2 := by
    obtain ⟨a,rfl⟩ := F.surjective x
    obtain ⟨b,rfl⟩ := F.surjective y
    rw [iso_dist F,←n]
    exact cyc_dist_half a b
  have attained (x : V) : ∃ y,G.dist x y=Fintype.card V/2 := by
    obtain ⟨a,rfl⟩ := F.surjective x
    obtain ⟨b,bb⟩ := cyc_half_attained a
    exact ⟨F b,(iso_dist F a b).trans (bb.trans (congrArg (·/2) n))⟩
  let _ : Nonempty V := conn.nonempty
  let x : V := F 0
  let R : Set ℕ := {r | ∃ v : V, ∀ w, G.dist v w ≤ r}
  have A : Fintype.card V/2∈R := ⟨x,hi x⟩
  have B : Fintype.card V/2≤radiusNat G := by
    have mem := Nat.sInf_mem (show R.Nonempty from ⟨_,A⟩)
    change ∃ v : V,∀ w,G.dist v w≤radiusNat G at mem
    obtain ⟨v,h⟩ := mem
    obtain ⟨w,eq⟩ := attained v
    exact eq ▸ h w
  refine ⟨le_antisymm (Nat.sInf_le A) B,?_⟩
  have unbounded : G.ediam≠⊤ := (connected_iff_ediam_ne_top (G:=G)).mp conn
  obtain ⟨a,b,h⟩ := G.exists_dist_eq_diam
  obtain ⟨y,l⟩ := attained x
  have dl : G.dist x y≤G.diam := dist_le_diam unbounded
  exact le_antisymm (h ▸ hi a b) (l ▸ dl)

theorem total_regular_two_upper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (deg : ∀ v,G.degree v=2) :
    totalNumber G≤Fintype.card V/2+1 := by
  obtain ⟨k,⟨F⟩⟩ := regular_two_iso G conn deg
  have n := Fintype.card_congr F.toEquiv
  rw [Fintype.card_fin] at n
  let S := (totalSet k).map F.toEquiv.toEmbedding
  have d : TotalDominates G S := by
    intro v
    obtain ⟨a,rfl⟩ := F.surjective v
    obtain ⟨b,bm,ad⟩ := total_set_valid k a
    exact ⟨F b,mem_map.mpr ⟨b,bm,rfl⟩,F.map_rel_iff.mpr ad⟩
  have i : totalNumber G≤S.card := Nat.sInf_le ⟨S,d,rfl⟩
  rw [Finset.card_map] at i
  rw [←n]
  exact i.trans (total_set_small k)

theorem total_radius_diameter_eulerian_subcubic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (nt : 2≤Fintype.card V) (even : ∀ v,Even (G.degree v))
    (cap : ∀ v,G.degree v≤3) :
    totalNumber G-1≤radiusNat G ∧ totalNumber G-1≤G.diam := by
  obtain ⟨k,⟨F⟩⟩ := nontrivial_eulerian_subcubic_iso G conn nt even cap
  have deg (v : V) : G.degree v=2 := by
    obtain ⟨x,rfl⟩ := F.surjective v
    rw [F.degree_eq,cycleGraph_degree_three_le]
  obtain ⟨R,D⟩ := radius_diameter_regular_two G conn deg
  have H := total_regular_two_upper G conn deg
  omega

#print axioms total_radius_diameter_eulerian_subcubic
end CompleteCycle
