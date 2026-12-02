import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-! A connected cubic planar counterexample to normalized AutoGraphForge row 1151.
The explicit drawing and the matching exhaustion are independently certified. -/
namespace PlanarSaturation
open Finset SimpleGraph

abbrev V := Fin 18
abbrev E := Fin 27

def endsPair : E → V × V :=
  ![(0,3),(0,4),(0,5),(1,5),(1,6),(1,7),(2,7),(2,9),(2,11),(3,6),(3,11),
    (4,9),(4,13),(5,8),(6,10),(7,10),(8,13),(8,17),(9,14),(10,11),
    (12,14),(12,15),(12,17),(13,16),(14,15),(15,16),(16,17)]

def ends (i : E) : Finset V := {(endsPair i).1,(endsPair i).2}

theorem distinct_ends : ∀ i : E, (endsPair i).1 ≠ (endsPair i).2 := by decide
theorem ends_injective : Function.Injective ends := by decide

private def Rel (u v : V) : Prop := ∃ e : E, ends e={u,v}
private instance : DecidableRel Rel := fun _ _ => inferInstanceAs (Decidable (∃ _ : E, _))

def G : SimpleGraph V where
  Adj := Rel
  symm := ⟨by
    intro x y
    rintro ⟨e,he⟩
    exact ⟨e,he.trans (pair_comm _ _)⟩⟩
  loopless := ⟨by
    intro x
    rintro ⟨e,he⟩
    have hc : (ends e).card=2 := by simp [ends,distinct_ends]
    rw [he] at hc
    simp at hc⟩

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel Rel)

theorem cubic : ∀ v, G.degree v=3 := by decide

private def parent : V → V := ![0,5,11,0,0,0,3,1,5,4,6,3,14,4,9,14,13,8]
private def level : V → ℕ := ![0,2,3,1,1,1,2,3,2,2,3,2,4,2,3,4,3,3]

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

def TotalDom (D : Finset V) : Prop := ∀ v, ∃ d∈D, G.Adj v d

def D0 : Finset V := {0,4,7,10,12,17}
theorem dom_upper : TotalDom D0 ∧ D0.card=6 := by unfold TotalDom; decide

theorem dom_lower (D : Finset V) (hD : TotalDom D) : 6≤D.card := by
  have H : (univ : Finset V) ⊆ D.biUnion (fun x => G.neighborFinset x) := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := hD x
    exact mem_biUnion.mpr ⟨y,hy,(G.mem_neighborFinset _ _).mpr hxy.symm⟩
  have h₁ := card_le_card H
  have h₂ : (D.biUnion (fun x => G.neighborFinset x)).card ≤ 3*D.card := by
    calc _ ≤ ∑ y∈D, (G.neighborFinset y).card := card_biUnion_le
      _ = ∑ _y∈D, 3 := sum_congr rfl fun y _ => cubic y
      _ = _ := by simp [Nat.mul_comm]
  have h₀ : (univ : Finset V).card=18 := by decide
  omega

def Matching (M : Finset E) : Prop :=
  ∀ a∈M, ∀ b∈M, a≠b → Disjoint (ends a) (ends b)

def Maximal (M : Finset E) : Prop :=
  Matching M ∧ ∀ e : E, ∃ i∈M, ¬Disjoint (ends i) (ends e)

def M0 : Finset E := {0,3,6,12,14,17,24}
theorem match_upper : Maximal M0 ∧ M0.card=7 := by unfold Maximal Matching; decide

def indices : List E := List.finRange 27

def occupied (U : V → Bool) : Finset V := univ.filter (fun v => U v=true)

def free (U : V → Bool) (i : E) : Bool :=
  !(U (endsPair i).1 || U (endsPair i).2)

def touching (i j : E) : Bool :=
  let (a,b) := endsPair i
  let (c,d) := endsPair j
  (a==c || a==d) || (b==c || b==d)

def add (U : V → Bool) (i : E) (v : V) : Bool :=
  U v || (v==(endsPair i).1 || v==(endsPair i).2)

private theorem free_iff (U : V → Bool) (i : E) :
    free U i=true ↔ Disjoint (occupied U) (ends i) := by
  simp [free, occupied, ends, Finset.disjoint_left]
  grind

private theorem touching_iff (i j : E) :
    touching i j=true ↔ ¬Disjoint (ends i) (ends j) := by
  have H (a b c d : V) :
      ((a==c || a==d) || (b==c || b==d))=true ↔
      ¬Disjoint ({a,b}:Finset V) {c,d} := by
    simp [Finset.disjoint_left]
    tauto
  exact H _ _ _ _

private theorem add_correct (U : V → Bool) (i : E) :
    occupied (add U i)=occupied U ∪ ends i := by
  ext v
  simp [occupied,add,ends]
  tauto

def firstMiss (U : V → Bool) : Option E :=
  indices.find? (free U)

def trial : ℕ → (V → Bool) → Bool
  | 0, U => (firstMiss U).isNone
  | k+1, U => match firstMiss U with
    | none => true
    | some e => indices.any fun a => free U a && touching a e && trial k (add U a)

private theorem trial_complete (k : ℕ) (U : V → Bool) (M : Finset E)
    (hs : M.card≤k) (hm : Matching M)
    (hfree : ∀ a∈M, Disjoint (occupied U) (ends a))
    (hcover : ∀ e : E, ¬Disjoint (occupied U) (ends e) ∨ ∃ a∈M, ¬Disjoint (ends a) (ends e)) :
    trial k U = true := by
  induction k generalizing U M with
  | zero =>
    have hM : M=∅ := card_eq_zero.mp (by omega)
    rw [hM] at hcover
    cases hf : firstMiss U with
    | none => simp [trial,hf]
    | some e =>
      have hf' : Disjoint (occupied U) (ends e) := (free_iff U e).mp (List.find?_some hf)
      exact ((hcover e).elim (fun h => h hf') (by simp)).elim
  | succ k ih =>
    cases hf : firstMiss U with
    | none => simp [trial,hf]
    | some e =>
      have hf' : Disjoint (occupied U) (ends e) := (free_iff U e).mp (List.find?_some hf)
      obtain ⟨a,ma,ha⟩ := (hcover e).resolve_left (by simp [hf'])
      have hc : (M.erase a).card≤k := by
        have h := card_erase_add_one ma
        omega
      have sub : M.erase a ⊆ M := fun _ h => (mem_erase.mp h).2
      have hm' : Matching (M.erase a) := fun b hb c hc => hm b (sub hb) c (sub hc)
      have hfree' : ∀ b∈M.erase a, Disjoint (occupied (add U a)) (ends b) := by
        intro b hb
        obtain ⟨ne,mb⟩ := mem_erase.mp hb
        rw [add_correct]
        exact disjoint_union_left.mpr ⟨hfree b mb, hm a ma b mb ne.symm⟩
      have hcover' (e : E) :
          ¬Disjoint (occupied (add U a)) (ends e) ∨ ∃ b∈M.erase a, ¬Disjoint (ends b) (ends e) := by
        rw [add_correct]
        rcases hcover e with hh|⟨b,hb,hh⟩
        · exact Or.inl fun he => hh (disjoint_union_left.mp he).1
        · by_cases eq : b=a
          · exact Or.inl fun he => hh (eq ▸ (disjoint_union_left.mp he).2)
          · exact Or.inr ⟨b,mem_erase.mpr ⟨eq,hb⟩,hh⟩
      rw [trial,hf,List.any_eq_true]
      refine ⟨a,List.mem_finRange a,?_⟩
      simp [(free_iff U a).mpr (hfree a ma),(touching_iff a e).mpr ha,
        ih (add U a) (M.erase a) hc hm' hfree' hcover']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem exact_replay : trial 6 (fun _ => false) = false := by decide

theorem match_lower (M : Finset E) (hm : Maximal M) : 7≤M.card := by
  by_contra hn
  have h := trial_complete 6 (fun _ => false) M (by omega) hm.1
    (by intro a ha; simp [occupied]) (fun e => Or.inr (hm.2 e))
  rw [exact_replay] at h
  contradiction

noncomputable def domination := sInf {n : ℕ | ∃ D : Finset V,TotalDom D ∧ D.card=n}
noncomputable def saturation := sInf {n : ℕ | ∃ M : Finset E,Maximal M ∧ M.card=n}

theorem exact_values : domination=6 ∧ saturation=7 := by
  have hD : 6∈{n : ℕ | ∃ D : Finset V,TotalDom D ∧ D.card=n} := ⟨D0,dom_upper⟩
  have hM : 7∈{n : ℕ | ∃ M : Finset E,Maximal M ∧ M.card=n} := ⟨M0,match_upper⟩
  constructor
  · apply le_antisymm (Nat.sInf_le hD)
    obtain ⟨D,hd,he⟩ := Nat.sInf_mem ⟨_,hD⟩
    exact (dom_lower _ hd).trans he.le
  · apply le_antisymm (Nat.sInf_le hM)
    obtain ⟨M,hm,he⟩ := Nat.sInf_mem ⟨_,hM⟩
    exact (match_lower _ hm).trans he.le

#print axioms cubic
#print axioms exact_replay
#print axioms exact_values


def posZ : V → ℤ × ℤ :=
  ![(379434,672515),(379085,692226),(294305,839400),(356945,721627),
    (342900,701818),(438473,594117),(359821,721633),(338937,760906),
    (556917,417615),(212395,986607),(343441,751079),(331564,770692),
    (1418584,8),(436857,446336),(3,1418588),(-8,6),(410759,219584),
    (795413,212403)]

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

private theorem segment_swap (a b p : Point) : Segment a b p ↔ Segment b a p := by
  have hh (c d : Point) : Segment c d p → Segment d c p := by
    rintro ⟨t,h₁,h₂,rfl⟩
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

theorem normalized_1151 :
    G.Connected ∧ (∀ v, G.degree v=3) ∧ StraightLinePlanar ∧
    1<Fintype.card V ∧ domination=6 ∧ saturation=7 ∧ ¬saturation≤domination := by
  refine ⟨connected,cubic,⟨pos,explicit_planar_drawing⟩,by decide,exact_values.1,exact_values.2,?_⟩
  rw [exact_values.1,exact_values.2]
  decide

#print axioms explicit_planar_drawing
#print axioms normalized_1151

end PlanarSaturation
