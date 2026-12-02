import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The radial graph of the octahedron refutes row 520. -/
namespace RadialRainbow
open Finset SimpleGraph
abbrev V := Fin 14
abbrev E := Fin 24

def endsPair : E → V × V :=
  ![(0,6),(2,6),(4,6),(0,7),(2,7),(5,7),(0,8),(3,8),(4,8),(0,9),(3,9),(5,9),
    (1,10),(2,10),(4,10),(1,11),(2,11),(5,11),(1,12),(3,12),(4,12),(1,13),(3,13),(5,13)]

def ends (i : E) : Finset V := {(endsPair i).1,(endsPair i).2}

theorem distinct_ends : ∀ i : E, (endsPair i).1 ≠ (endsPair i).2 := by decide
theorem ends_injective : Function.Injective ends := by decide +revert

def A (u v : V) : Prop := ∃ i : E, ends i = ({u,v} : Finset V)
private instance (u v : V) : Decidable (A u v) :=
  inferInstanceAs (Decidable (∃ i : E, ends i = ({u,v} : Finset V)))

theorem a_ne : ∀ u v : V, A u v → u ≠ v := by
  intro u v h rfl
  obtain ⟨i,hi⟩ := h
  have ha : (endsPair i).1 ∈ ends i := mem_insert_self _ _
  have hb : (endsPair i).2 ∈ ends i := mem_insert_of_mem (mem_singleton_self _)
  rw [hi] at ha hb
  simp at ha hb
  exact distinct_ends i (ha.trans hb.symm)

def G : SimpleGraph V where
  Adj := A
  symm := ⟨fun _ _ ⟨i,hi⟩ => ⟨i,hi.trans (pair_comm _ _)⟩⟩
  loopless := ⟨fun u h => a_ne u u h rfl⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (A u v))

def C (v : V) : Prop := v.val < 6
instance (v : V) : Decidable (C v) := inferInstanceAs (Decidable (v.val < 6))
def F : Finset V := univ.filter (fun v => ¬ C v)

theorem bipartite_edge : ∀ u v : V, G.Adj u v → (C u ↔ ¬C v) := by decide

theorem trianglefree (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w) : ¬G.Adj v w := by
  have e := bipartite_edge u v huv
  have f := bipartite_edge u w huw
  intro hvw
  have h := bipartite_edge v w hvw
  tauto

private def parent : V → V := ![0,10,6,8,6,7,0,0,0,0,2,2,3,3]
private def level : V → ℕ := ![0,4,2,2,2,2,1,1,1,1,3,3,3,3]

private theorem parent_spec : ∀ v : V, v≠0 → G.Adj (parent v) v ∧ level (parent v)<level v := by
  decide

theorem connected : G.Connected := by
  have H (v : V) : G.Reachable 0 v := by
    induction hn : level v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v=0
      · subst v; exact .rfl
      · have ⟨e,lt⟩ := parent_spec v hv
        have h := ih (level (parent v)) (hn ▸ lt) (parent v) rfl
        exact h.trans e.reachable
  exact SimpleGraph.Connected.mk (fun u v => (H u).symm.trans (H v))

def Covered (J : Finset E) (U : Finset V) : Prop := ∀ u ∈ U, ∃ i ∈ J, u ∈ ends i

def EdgeCover (J : Finset E) : Prop := Covered J univ

def fp (e : E) : V := (endsPair e).2
theorem is_fp : ∀ (v : V) (e : E), v ∈ F → v ∈ ends e → v = fp e := by decide

theorem edgecover_min (J : Finset E) (hJ : EdgeCover J) : 8 ≤ J.card := by
  have hc : F.card = 8 := by decide
  rw [← hc]
  apply (card_le_card (t := J.image fp) ?_).trans card_image_le
  intro v hv
  obtain ⟨e,he,hv'⟩ := hJ v (mem_univ v)
  exact mem_image.mpr ⟨e,he,(is_fp v e hv hv').symm⟩

def exactCover : Finset E := {0,3,6,10,12,16,20,23}

theorem edgecover_eight : exactCover.card = 8 ∧ EdgeCover exactCover := by
  change _ ∧ ∀ u ∈ (univ : Finset V), ∃ i ∈ exactCover, u ∈ ends i
  decide

def Rainbow (f : V → Option (Fin 3)) : Prop :=
  ∀ v, f v = none → ∀ c : Fin 3, ∃ w, G.Adj v w ∧ f w = some c

def Weight (f : V → Option (Fin 3)) : ℕ := (univ.filter (fun v => f v ≠ none)).card

def paint : V → Option (Fin 3) := ![some 0,some 0,some 1,some 1,some 2,some 2,
  none,none,none,none,none,none,none,none]

theorem rainbow_six : Weight paint = 6 ∧ Rainbow paint := by
  change _ ∧ ∀ v, paint v = none → ∀ c : Fin 3, ∃ w, G.Adj v w ∧ paint w = some c
  decide

def nbr (v : V) : Finset V := univ.filter (G.Adj v)

theorem nbr_sizes : ∀ v, (nbr v).card = if C v then 4 else 3 := by decide

private theorem all_nbr_of_unpainted_face {f : V → Option (Fin 3)} (h : Rainbow f)
    {v : V} (hv : ¬ C v) (h0 : f v = none) : ∀ w, G.Adj v w → f w ≠ none := by
  classical
  have W := h v h0
  choose z hz using W
  have inj : Function.Injective z := by
    intro a b he
    have H := (hz a).2.symm.trans (he ▸ (hz b).2)
    exact Option.some.inj H
  let T := (univ : Finset (Fin 3)).image z
  have hT : T ⊆ nbr v := by
    intro w hw
    obtain ⟨c,_,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,(hz c).1⟩
  have he : T.card = (nbr v).card := by
    rw [card_image_of_injective _ inj,nbr_sizes,if_neg hv]
    decide
  have same := eq_of_subset_of_card_le hT he.ge
  intro w hw hW
  have hwt : w ∈ T := same ▸ mem_filter.mpr ⟨mem_univ _,hw⟩
  obtain ⟨c,_,rfl⟩ := mem_image.mp hwt
  rw [(hz c).2] at hW
  nomatch hW

theorem rainbow_min {f : V → Option (Fin 3)} (h : Rainbow f) : 6 ≤ Weight f := by
  classical
  let K := (univ : Finset V).filter (fun v => f v ≠ none)
  have hc : ((univ : Finset V).filter C).card = 6 := by decide
  by_contra few
  have kfew : K.card < 6 := Nat.lt_of_not_ge few
  have hz : ∃ v, C v ∧ f v = none := by
    by_contra hZ
    have H : univ.filter C ⊆ K := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,fun hv0 => hZ ⟨v,(mem_filter.mp hv).2,hv0⟩⟩
    have c := card_le_card H
    omega
  obtain ⟨v,hv,hv0⟩ := hz
  have hvn : (nbr v).card = 4 := by rw [nbr_sizes,if_pos hv]
  have hi : nbr v ⊆ K := by
    intro w hw
    have e := (mem_filter.mp hw).2
    have nw : ¬ C w := (bipartite_edge v w e).mp hv
    refine mem_filter.mpr ⟨mem_univ _,fun hw0 => ?_⟩
    exact (all_nbr_of_unpainted_face h nw hw0 v e.symm) hv0
  have allFace : F ⊆ K := by
    intro w hw
    have hW : ¬ C w := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,fun hw0 => ?_⟩
    have wi : nbr w ⊆ K := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,all_nbr_of_unpainted_face h hW hw0 x (mem_filter.mp hx).2⟩
    have dis : Disjoint (nbr v) (nbr w) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have p := bipartite_edge v x (mem_filter.mp hx).2
      have q := bipartite_edge w x (mem_filter.mp hy).2
      tauto
    have hu := card_le_card (union_subset hi wi)
    rw [card_union_of_disjoint dis,hvn,nbr_sizes,if_neg hW] at hu
    omega
  have c := card_le_card allFace
  have hF : F.card = 8 := by decide
  omega

def posZ : V → ℤ × ℤ :=
  ![(-2,-2),(181,181),(449,1),(91,181),(-1,449),(181,91),(-101,-98),
    (211,28),(30,210),(92,89),(208,211),(269,89),(91,271),(149,148)]

private def zDet (a b c : V) : ℤ :=
  ((posZ b).1-(posZ a).1)*((posZ c).2-(posZ a).2) -
  ((posZ b).2-(posZ a).2)*((posZ c).1-(posZ a).1)

private def ZSide (i j : E) : Prop :=
  let v := zDet (endsPair i).1 (endsPair i).2 (endsPair j).1
  let w := zDet (endsPair i).1 (endsPair i).2 (endsPair j).2
  (0<v ∧ 0<w) ∨ (v<0 ∧ w<0)

private instance (i j : E) : Decidable (ZSide i j) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

set_option maxHeartbeats 1500000 in
theorem coordinate_separation : ∀ i j : E, Disjoint (ends i) (ends j) →
    ZSide i j ∨ ZSide j i := by decide

set_option maxHeartbeats 1500000 in
theorem coordinate_nondegenerate : ∀ i : E, ∀ v : V,
    v∉ends i → zDet (endsPair i).1 (endsPair i).2 v ≠ 0 := by decide

theorem posZ_injective : Function.Injective posZ := by decide

abbrev Point := ℝ×ℝ
def pos (v : V) : Point := ((posZ v).1,(posZ v).2)

private def det (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

private theorem det_pos_z (a b c : V) : det (pos a) (pos b) (pos c) = (zDet a b c : ℝ) := by
  simp [det,pos,zDet]

private def mix (a b : Point) (t : ℝ) : Point :=
  ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)

private theorem det_mix (a b c d : Point) (t : ℝ) :
    det a b (mix c d t)=(1-t)*det a b c+t*det a b d := by
  simp [det,mix]
  ring

private theorem det_start (a b : Point) : det a b a=0 := by simp [det]
private theorem det_end (a b : Point) : det a b b=0 := by simp [det]; ring
private theorem det_swap (a b c : Point) : det b a c = - det a b c := by simp [det]; ring

/-- The entire closed real segment, not a discrete sample. -/
def Segment (a b p : Point) : Prop := ∃ t : ℝ, 0≤t ∧ t≤1 ∧ p=mix a b t

theorem segment_swap (a b p : Point) : Segment a b p ↔ Segment b a p := by
  have hh (c d : Point) : Segment c d p → Segment d c p := by
    rintro ⟨t,h₁,h₂,rfl⟩
    change ∃ v, _ ∧ _ ∧ mix c d t=mix d c v
    refine ⟨1-t,by linarith,by linarith,?_⟩
    simp [mix]
    constructor <;> ring
  exact ⟨hh a b,hh b a⟩

private theorem segment_det {a b p : Point} (h : Segment a b p) : det a b p=0 := by
  obtain ⟨t,_,_,rfl⟩ := h
  simp [det_mix,det_start,det_end]

private theorem same_side_no_intersection {a b c d p : Point}
    (h : (0<det a b c ∧ 0<det a b d) ∨ (det a b c<0 ∧ det a b d<0))
    (h₁ : Segment a b p) (h₂ : Segment c d p) : False := by
  have hz := segment_det h₁
  obtain ⟨t,ht,ht',rfl⟩ := h₂
  change det a b (mix c d t)=0 at hz
  rw [det_mix] at hz
  have hsum (u v : ℝ) (hu : 0<u) (hv : 0<v) : 0 < (1-t)*u+t*v := by
    by_cases h : t=0
    · simpa [h] using hu
    · have hpos : 0<t := lt_of_le_of_ne ht (Ne.symm h)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hu.le) (mul_pos hpos hv)
  rcases h with hp|hn
  · have := hsum _ _ hp.1 hp.2
    linarith
  · have := hsum (-det a b c) (-det a b d) (by linarith [hn.1]) (by linarith [hn.2])
    linarith

def OnEdge (i : E) (p : Point) : Prop := Segment (pos (endsPair i).1) (pos (endsPair i).2) p

private theorem orient_edge (i : E) {x : V} (hx : x∈ends i) :
    ∃ z, x≠z ∧ ends i={x,z} ∧ (∀ p, OnEdge i p ↔ Segment (pos x) (pos z) p) ∧
      (∀ w, w∉ends i → det (pos x) (pos z) (pos w) ≠0) := by
  simp only [ends,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · refine ⟨_,distinct_ends i,rfl,?_,?_⟩
    · intro p; rfl
    · intro w hw
      have hh := coordinate_nondegenerate i w hw
      rw [det_pos_z]
      exact_mod_cast hh
  · refine ⟨_,(distinct_ends i).symm,pair_comm _ _,?_,?_⟩
    · intro p
      exact segment_swap _ _ _
    · intro w hw
      have hh := coordinate_nondegenerate i w hw
      rw [det_swap,det_pos_z,neg_ne_zero]
      exact_mod_cast hh

/-- Edges meet only at a graph vertex they share. -/
theorem drawing_edges (i j : E) (hne : i≠j) (p : Point) (hi : OnEdge i p) (hj : OnEdge j p) :
    ∃ x∈ends i, x∈ends j ∧ p=pos x := by
  by_cases hd : Disjoint (ends i) (ends j)
  · have rs (a b : E) (h : ZSide a b) :
        (0<det (pos (endsPair a).1) (pos (endsPair a).2) (pos (endsPair b).1) ∧
         0<det (pos (endsPair a).1) (pos (endsPair a).2) (pos (endsPair b).2)) ∨
        (det (pos (endsPair a).1) (pos (endsPair a).2) (pos (endsPair b).1)<0 ∧
         det (pos (endsPair a).1) (pos (endsPair a).2) (pos (endsPair b).2)<0) := by
      unfold ZSide at h
      simp only [det_pos_z]
      exact_mod_cast h
    rcases coordinate_separation i j hd with h|h
    · exact (same_side_no_intersection (rs i j h) hi hj).elim
    · exact (same_side_no_intersection (rs j i h) hj hi).elim
  · obtain ⟨x,hxi,hxj⟩ := not_disjoint_iff.mp hd
    refine ⟨x,hxi,hxj,?_⟩
    obtain ⟨u,_,ei,si,di⟩ := orient_edge i hxi
    obtain ⟨v,hxv,ej,sj,_⟩ := orient_edge j hxj
    have hv : v∉ends i := by
      rw [ei]
      simp only [mem_insert,mem_singleton]
      intro hh
      rcases hh with h|h
      · exact hxv h.symm
      · exact hne (ends_injective (ei.trans (by rw [ej,h])))
    have hz := segment_det ((si p).mp hi)
    obtain ⟨t,_,_,rfl⟩ := (sj p).mp hj
    change det (pos x) (pos u) (mix (pos x) (pos v) t)=0 at hz
    change mix (pos x) (pos v) t=pos x
    rw [det_mix,det_start,mul_zero,zero_add] at hz
    have ht : t=0 := (mul_eq_zero.mp hz).resolve_right (di v hv)
    simp [mix,ht]

/-- Every placed vertex is distinct and a vertex not incident with an edge
lies off that edge. Together with drawing_edges this is a planar drawing. -/
theorem explicit_planar_drawing :
    Function.Injective pos ∧
    (∀ i v, v∉ends i → ¬OnEdge i (pos v)) ∧
    (∀ i j p, i≠j → OnEdge i p → OnEdge j p →
      ∃ x∈ends i, x∈ends j ∧ p=pos x) := by
  refine ⟨?_,?_,fun i j p ne hi hj => drawing_edges i j ne p hi hj⟩
  · intro x y he
    apply posZ_injective
    have e1 : ((posZ x).1 : ℝ)=((posZ y).1 : ℝ) := congrArg Prod.fst he
    have e2 : ((posZ x).2 : ℝ)=((posZ y).2 : ℝ) := congrArg Prod.snd he
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  · intro i v hv hh
    have hz := segment_det hh
    rw [det_pos_z] at hz
    exact coordinate_nondegenerate i v hv (by exact_mod_cast hz)




def StraightLinePlanar : Prop :=
  ∃ place : V → Point, Function.Injective place ∧
  (∀ i v, v∉ends i → ¬Segment (place (endsPair i).1) (place (endsPair i).2) (place v)) ∧
  (∀ i j p, i≠j →
    Segment (place (endsPair i).1) (place (endsPair i).2) p →
    Segment (place (endsPair j).1) (place (endsPair j).2) p →
    ∃ x∈ends i, x∈ends j ∧ p=place x)

theorem normalized_520 :
    G.Connected ∧ StraightLinePlanar ∧
    (∀ u v w, G.Adj u v → G.Adj u w → ¬G.Adj v w) ∧
    (∃ f, Rainbow f ∧ Weight f=6) ∧ (∀ f, Rainbow f → 6≤Weight f) ∧
    (∃ J, EdgeCover J ∧ J.card=8) ∧ (∀ J, EdgeCover J → 8≤J.card) := by
  exact ⟨connected,⟨pos,explicit_planar_drawing⟩,trianglefree,
    ⟨paint,rainbow_six.2,rainbow_six.1⟩,fun _ => rainbow_min,
    ⟨exactCover,edgecover_eight.2,edgecover_eight.1⟩,edgecover_min⟩

#print axioms normalized_520

end RadialRainbow
