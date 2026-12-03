import OuterDiameterUpper
import TightOuterLabels
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! Explicit equality witnesses for every positive outer-connected domination number. -/
namespace OuterDiameter.Tight
open Finset SimpleGraph
set_option maxHeartbeats 7500000

abbrev T (k : ℕ) := Fin (count k) ⊕ Fin k

def adj {k : ℕ} : T k→T k→Prop
  | .inl x,.inl y => (pathGraph (count k)).Adj x y
  | .inl x,.inr y => parent x=y
  | .inr x,.inl y => parent y=x
  | .inr _,.inr _ => False

def graph (k : ℕ) : SimpleGraph (T k) where
  Adj := adj
  symm := ⟨by
    rintro (x|x) (y|y) h
    · exact (show (pathGraph (count k)).Adj x y from h).symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x|x) e
    · exact (pathGraph (count k)).loopless.irrefl x e
    · exact e⟩

instance (k : ℕ) : DecidableRel (graph k).Adj := by
  intro x y
  rcases x with x|x <;> rcases y with y|y
  · change Decidable ((pathGraph (count k)).Adj x y)
    exact decidable_of_iff (x.val+1=y.val ∨ y.val+1=x.val) pathGraph_adj.symm
  · change Decidable (parent x=y)
    infer_instance
  · change Decidable (parent y=x)
    infer_instance
  · exact inferInstanceAs (Decidable False)

private theorem parent_ne {k : ℕ} {x y : Fin (count k)} (h : (pathGraph (count k)).Adj x y) :
    parent x≠parent y := by
  rcases pathGraph_adj.mp h with h|h
  · exact parent_adj_ne h
  · exact (parent_adj_ne h).symm

private theorem path_no_tri {k : ℕ} {x y z : Fin (count k)} (xy : (pathGraph (count k)).Adj x y)
    (xz : (pathGraph (count k)).Adj x z) (yz : (pathGraph (count k)).Adj y z) : False := by
  have a := pathGraph_adj.mp xy
  have b := pathGraph_adj.mp xz
  have c := pathGraph_adj.mp yz
  omega

theorem triangle_free (k : ℕ) :
    ∀ a b c,(graph k).Adj a b→(graph k).Adj a c→¬(graph k).Adj b c := by
  rintro (a|a) (b|b) (c|c) ab ac bc
  · exact path_no_tri ab ac bc
  · have h : parent a=parent b := (show parent a=c from ac).trans (show parent b=c from bc).symm
    exact parent_ne ab h
  · have h : parent a=parent c := (show parent a=b from ab).trans (show parent c=b from bc).symm
    exact parent_ne ac h
  · exact bc
  · have h : parent b=parent c := (show parent b=a from ab).trans (show parent c=a from ac).symm
    exact parent_ne bc h
  · exact ac
  · exact ab
  · exact ab

def centers (k : ℕ) : Finset (T k) := univ.map ⟨Sum.inr,Sum.inr_injective⟩
private theorem in_centers {k : ℕ} (x : Fin k) : Sum.inr x∈centers k :=
  mem_map.mpr ⟨x,mem_univ _,rfl⟩
private theorem out_centers {k : ℕ} (p : Fin (count k)) : Sum.inl p∉centers k := by
  intro h
  obtain ⟨c,_,e⟩ := mem_map.mp h
  change (Sum.inr c : T k)=Sum.inl p at e
  cases e
private theorem centers_card (k : ℕ) : (centers k).card=k := by
  rw [centers,card_map,card_univ,Fintype.card_fin]

private theorem path_connected {k : ℕ} (pos : 0<k) : (pathGraph (count k)).Connected := by
  obtain ⟨n,r⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (count_pos pos))
  rw [r]
  exact pathGraph_connected _

theorem connected (k : ℕ) (pos : 0<k) : (graph k).Connected := by
  let root : T k := .inl ⟨0,count_pos pos⟩
  let f : pathGraph (count k) →g graph k := ⟨Sum.inl,fun h=>h⟩
  have reach (x : T k) : (graph k).Reachable x root := by
    rcases x with x|x
    · exact ((path_connected pos) x ⟨0,count_pos pos⟩).map f
    · have e : (graph k).Adj (.inr x) (.inl (home x)) := home_parent x
      exact e.reachable.trans (((path_connected pos) (home x) ⟨0,count_pos pos⟩).map f)
  let _ : Nonempty (T k) := ⟨root⟩
  exact ⟨fun x y=>(reach x).trans (reach y).symm⟩

theorem outer (k : ℕ) (pos : 0<k) : OuterDominates (graph k) (centers k) := by
  constructor
  · rintro (p|c) nc
    · exact ⟨.inr (parent p),in_centers _,rfl⟩
    · exact (nc (in_centers _)).elim
  · let U : Set (T k) := {x|x∉centers k}
    let f : pathGraph (count k) →g (graph k).induce U :=
      ⟨fun x=>⟨.inl x,out_centers x⟩,fun h=>h⟩
    let root := f ⟨0,count_pos pos⟩
    have reach (y : U) : ((graph k).induce U).Reachable y root := by
      obtain ⟨x,hx⟩ := y
      rcases x with p|c
      · exact ((path_connected pos) p ⟨0,count_pos pos⟩).map f
      · exact (hx (in_centers c)).elim
    let _ : Nonempty U := ⟨root⟩
    exact ⟨fun x y=>(reach x).trans (reach y).symm⟩

def owner {k : ℕ} : T k → Fin k
  | .inl x => parent x
  | .inr x => x

theorem dominating_lower (k : ℕ) (S : Finset (T k))
    (h : ∀ x∉S,∃ y∈S,(graph k).Adj x y) : k≤S.card := by
  have inc : univ⊆S.image owner := by
    intro c _
    by_cases cx : Sum.inr c∈S
    · exact mem_image.mpr ⟨.inr c,cx,rfl⟩
    · obtain ⟨(p|d),ps,cp⟩ := h (.inr c) cx
      · exact mem_image.mpr ⟨.inl p,ps,cp⟩
      · exact cp.elim
  have le := (card_le_card inc).trans card_image_le
  rwa [card_univ,Fintype.card_fin] at le

theorem gamma_exact (k : ℕ) (pos : 0<k) : gamma (graph k)=k := by
  have ex : k∈{n : ℕ | ∃ S : Finset (T k),OuterDominates (graph k) S ∧ S.card=n} :=
    ⟨centers k,outer k pos,centers_card k⟩
  refine le_antisymm (Nat.sInf_le ex) ?_
  have h := Nat.sInf_mem ⟨_,ex⟩
  change ∃ S : Finset (T k),OuterDominates (graph k) S ∧ S.card=gamma (graph k) at h
  obtain ⟨S,d,e⟩ := h
  exact e ▸ dominating_lower k S d.1

def height {k : ℕ} : T k→ℕ
  | .inl x => outerHeight x
  | .inr x => centerHeight x

private theorem lip {k : ℕ} {a b : T k} (h : (graph k).Adj a b) : height b≤height a+1 := by
  rcases a with x|x <;> rcases b with y|y
  · have e : (pathGraph (count k)).Adj x y := h
    have step := pathGraph_adj.mp e
    change y.val+off k≤x.val+off k+1
    omega
  · have e : parent x=y := h
    subst y
    exact (height_attachment x).2
  · have e : parent y=x := h
    subst x
    exact (height_attachment y).1
  · exact h.elim

private theorem walk_limit {k : ℕ} {a b : T k} (w : (graph k).Walk a b) :
    height b≤height a+w.length := by
  induction w with
  | nil => simp
  | cons e _ ih =>
    have A := lip e
    simp only [Walk.length_cons]
    omega

theorem diameter_lower (k : ℕ) (pos : 0<k) : top k≤(graph k).diam := by
  let a : T k :=
    if off k=0 then .inl ⟨0,count_pos pos⟩ else .inr ⟨0,pos⟩
  let b : T k := .inr ⟨k-1,by omega⟩
  have ha : height a=0 := by
    by_cases h : off k=0
    · simp only [a,h,if_pos,height,outerHeight,Nat.zero_add]
    · have h' : off k=1 := by have H := offset k; omega
      simpa only [a,if_neg h,height] using first_height pos h'
  have hb : height b=top k := last_height pos
  have conn := connected k pos
  obtain ⟨w,ew⟩ := conn.exists_walk_length_eq_dist a b
  have A := walk_limit w
  rw [ha,hb,ew,zero_add] at A
  let _ : Nonempty (T k) := ⟨a⟩
  exact A.trans (dist_le_diam ((connected_iff_ediam_ne_top (G:=graph k)).mp conn))

theorem attained_for_every_k (k : ℕ) (pos : 0<k) :
    (graph k).Connected ∧ gamma (graph k)=k ∧ (graph k).diam=2*k-1 := by
  have cn := connected k pos
  have gam := gamma_exact k pos
  have lb := diameter_lower k pos
  have ub := outer_set_diam (graph k) cn (triangle_free k) (outer k pos)
  rw [centers_card] at ub
  unfold top at lb
  exact ⟨cn,gam,by omega⟩

#print axioms attained_for_every_k
end OuterDiameter.Tight
