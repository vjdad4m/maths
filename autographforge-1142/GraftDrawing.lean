import PlaneSlots
import AttachmentDrawing
import PlanarTheorem
import CubicGraft

namespace CubicAttachment.GraftDrawing
open Graft PlaneSlots PlaneDiagram PlanarCertificates OrientationGeometry
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

abbrev T (k : ℕ) := Unit ⊕ Twig k

def coreKey {k : ℕ} : Core k → ℕ
  | .inl i => 2*i.val
  | .inr (.inl i) => 2*i.val+1
  | .inr (.inr i) => 2*i.val+1

def coreDown {k : ℕ} : Core k → Bool
  | .inr (.inl _) => true
  | _ => false

theorem core_eq {k : ℕ} {a b : Core k} (H : coreKey a=coreKey b)
    (D : coreDown a=coreDown b) : a=b := by
  rcases a with a|(a|a) <;> rcases b with b|(b|b) <;>
    simp [coreKey,coreDown] at H D ⊢
  all_goals first | exact Fin.ext H | omega

def corePoint {k : ℕ} (a : Core k) : Point :=
  (bx (coreKey a),if coreDown a then -10 else 0)

def kit (S L : Kit) {k : ℕ} : T k → Kit
  | .inl _ => L
  | .inr _ => S

def node (S L : Kit) {k : ℕ} (t : T k) : Fin (kit S L t).size → VT S L k :=
  match t with
  | .inl _ => fun a=>.inr (.inl a)
  | .inr j => fun a=>.inr (.inr (j,a))

def ownerCore {k : ℕ} : T k → Core k
  | .inl _ => pathSupport 0
  | .inr j => supportOf j

def subslot {k : ℕ} : T k → Fin 3
  | .inl _ => 1
  | .inr (.inl false) => 0
  | .inr (.inl true) => 2
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (_,false))) => 0
  | .inr (.inr (.inr (_,true))) => 2

def slot {k : ℕ} (t : T k) : Slot := ⟨coreKey (ownerCore t),subslot t,coreDown (ownerCore t)⟩

theorem slot_injective (k : ℕ) : Function.Injective (slot (k:=k)) := by
  intro a b e
  have H := core_eq (congrArg Slot.key e) (congrArg Slot.down e)
  have D := congrArg Slot.sub e
  change ownerCore a=ownerCore b at H
  change subslot a=subslot b at D
  rcases a with ⟨⟩|(a|(a|⟨a,b₁⟩)) <;>
    rcases b with ⟨⟩|(b|(b|⟨b,b₂⟩))
  all_goals try cases a <;> simp [ownerCore,subslot,supportOf,pathSupport,extraSupport] at H D ⊢
  all_goals try cases b <;> simp [ownerCore,subslot,supportOf,pathSupport,extraSupport] at H D ⊢
  all_goals try cases b₁ <;> cases b₂ <;> simp [ownerCore,subslot,supportOf,pathSupport,extraSupport] at H D ⊢
  all_goals try simp [ownerCore,subslot,supportOf,pathSupport,extraSupport] at H D ⊢
  all_goals exact H

variable {S L : Kit} (A : DrawnKit S) (B : DrawnKit L)
variable {k : ℕ}

noncomputable def piece (t : T k) : DrawnKit (kit S L t) :=
  match t with | .inl _ => B | .inr _ => A

noncomputable def sign (s : Slot) : ℝ := if s.down then -1 else 1

noncomputable def positioned (t : T k) (v : Fin (kit S L t).size) : Point :=
  aff (sx (slot t)) (py (slot t)) (1/20000) (sign (slot t)) ((piece A B t).point v)

noncomputable def point : VT S L k → Point
  | .inl a => corePoint a
  | .inr (.inl a) => positioned A B (k:=k) (.inl ()) a
  | .inr (.inr (t,a)) => positioned A B (.inr t) a

@[simp] theorem point_node (t : T k) (a : Fin (kit S L t).size) :
    point A B (node S L t a)=positioned A B t a := by
  rcases t with ⟨⟩|t <;> rfl

@[simp] theorem point_core (a : Core k) :
    point A B (.inl a)=corePoint a := rfl

theorem sign_ne (s : Slot) : sign s≠0 := by
  cases h:s.down <;> norm_num [sign,h]

theorem positioned_independent (t : T k) :
    IndependentDrawing (kit S L t).G (positioned A B t) :=
  aff_independent (piece A B t).ok _ _ (by norm_num) (sign_ne (slot t))

theorem positioned_off (t : T k) :
    OffEdges (kit S L t).G (positioned A B t) :=
  aff_off (piece A B t).off _ _ (by norm_num) (sign_ne (slot t))

theorem positioned_port (t : T k) :
    positioned A B t (kit S L t).port=port (slot t) := by
  unfold positioned
  rw [(piece A B t).port0]
  simp [aff,port]

theorem positioned_box (t : T k) (a : Fin (kit S L t).size) :
    localBox (slot t) (positioned A B t a) := by
  have h := (piece A B t).horiz a
  have g := (piece A B t).above a
  change sx _ - 1≤sx _+(1/20000)*_ ∧ sx _+(1/20000)*_≤sx _+1 ∧ _
  refine ⟨by linarith [h.1],by linarith [h.2],?_⟩
  cases e:(slot t).down <;> simp [positioned,py,aff,sign,e] <;> linarith

theorem local_segment (t : T k) (u v : Fin (kit S L t).size) {p : Point}
    (h : Segment (positioned A B t u) (positioned A B t v) p) : localBox (slot t) p := by
  have a:=positioned_box A B t u
  have b:=positioned_box A B t v
  have x:=segment_x_bounds h a.1 b.1 a.2.1 b.2.1
  refine ⟨x.1,x.2,?_⟩
  cases e:(slot t).down
  · have u:=a.2.2; have v:=b.2.2
    simp [e] at u v ⊢
    have H := segment_y_bounds h u v (le_max_left _ _) (le_max_right _ _)
    exact H.1
  · have u:=a.2.2; have v:=b.2.2
    simp [e] at u v ⊢
    have H := segment_y_bounds h (min_le_left _ _) (min_le_right _ _) u v
    exact H.2

inductive Shape (S L : Kit) (k : ℕ) : VT S L k → VT S L k → Prop
  | spine (a b : Core k) (aUp : coreDown a=false) (bUp : coreDown b=false)
      (step : coreKey a+1=coreKey b) : Shape S L k (.inl a) (.inl b)
  | rib (i : Fin k) : Shape S L k (.inl (extraSupport i)) (.inl (center i))
  | join (t : T k) : Shape S L k (.inl (ownerCore t)) (node S L t (kit S L t).port)
  | inside (t : T k) (a b : Fin (kit S L t).size) (h : (kit S L t).G.Adj a b) :
      Shape S L k (node S L t a) (node S L t b)

theorem shape {a b : VT S L k} (h : (net S L k).Adj a b) :
    Shape S L k a b ∨ Shape S L k b a := by
  rcases a with a|(a|⟨t,a⟩) <;> rcases b with b|(b|⟨u,b⟩)
  · change coreAdj a b at h
    rcases a with a|(a|a) <;> rcases b with b|(b|b) <;> simp [coreAdj] at h
    · rcases h with rfl|rfl
      · exact Or.inl (.spine _ _ rfl rfl rfl)
      · exact Or.inr (.spine _ _ rfl rfl (by simp [coreKey,Fin.val_succ]; omega))
    · subst b; exact Or.inl (.rib a)
    · rcases h with rfl|rfl
      · exact Or.inr (.spine _ _ rfl rfl rfl)
      · exact Or.inl (.spine _ _ rfl rfl (by simp [coreKey,Fin.val_succ]; omega))
    · subst b; exact Or.inr (.rib a)
  · change a=pathSupport 0 ∧ b=L.port at h
    obtain ⟨rfl,rfl⟩ := h
    exact Or.inl (.join (.inl ()))
  · change a=supportOf u ∧ b=S.port at h
    obtain ⟨rfl,rfl⟩ := h
    exact Or.inl (.join (.inr u))
  · change b=pathSupport 0 ∧ a=L.port at h
    obtain ⟨rfl,rfl⟩ := h
    exact Or.inr (.join (.inl ()))
  · exact Or.inl (.inside (.inl ()) a b h)
  · exact False.elim h
  · change b=supportOf t ∧ a=S.port at h
    obtain ⟨rfl,rfl⟩ := h
    exact Or.inr (.join (.inr t))
  · exact False.elim h
  · change t=u ∧ S.G.Adj a b at h
    obtain ⟨rfl,H⟩ := h
    exact Or.inl (.inside (.inr t) a b H)

theorem spine_segment (a b : Core k) {p : Point}
    (h : Segment (corePoint a) (corePoint b) p)
    (aUp : coreDown a=false) (bUp : coreDown b=false) (step : coreKey a+1=coreKey b) : horizontal (coreKey a) p := by
  have lr : bx (coreKey a)≤bx (coreKey b) := by
    unfold bx
    have o : coreKey a≤coreKey b := by omega
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr o) (by norm_num)
  have x := segment_x_bounds h (le_refl _) lr lr (le_refl _)
  have y : p.2=0 := by
    obtain ⟨t,t0,t1,rfl⟩:=h
    change (1-t)*(corePoint a).2+t*(corePoint b).2=0
    simp [corePoint,aUp,bUp]
  exact ⟨x.1,by simpa only [step] using x.2,y⟩

theorem rib_segment (i : Fin k) {p : Point}
    (h : Segment (corePoint (extraSupport i)) (corePoint (center i)) p) :
    vertical (2*i.val+1) p := by
  have x : p.1=bx (2*i.val+1) := by
    obtain ⟨t,t0,t1,rfl⟩:=h
    change (1-t)*bx (2*i.val+1)+t*bx (2*i.val+1)=bx (2*i.val+1)
    ring
  exact ⟨x,segment_y_bounds h (by norm_num [corePoint,extraSupport,coreDown])
      (by norm_num [corePoint,center,coreDown]) (by norm_num [corePoint,extraSupport,coreDown])
      (by norm_num [corePoint,center,coreDown])⟩

theorem join_segment (t : T k) {p : Point}
    (h : Segment (corePoint (ownerCore t))
      (positioned A B t (kit S L t).port) p) : link (slot t) p := by
  rw [positioned_port] at h
  exact h

def Common {V : Type*} (a b c d : V) : Prop := a=c ∨ a=d ∨ b=c ∨ b=d

theorem common_swap_edges {V : Type*} {a b c d : V} (h : Common c d a b) : Common a b c d := by
  unfold Common at h ⊢
  grind

theorem common_swap_left {V : Type*} {a b c d : V} (h : Common b a c d) : Common a b c d := by
  unfold Common at h ⊢
  tauto

theorem common_swap_right {V : Type*} {a b c d : V} (h : Common a b d c) : Common a b c d := by
  unfold Common at h ⊢
  tauto

theorem spine_spine {a b c d : Core k}
    (aU : coreDown a=false) (bU : coreDown b=false)
    (cU : coreDown c=false) (dU : coreDown d=false)
    (s1 : coreKey a+1=coreKey b) (s2 : coreKey c+1=coreKey d)
    {p : Point} (h : horizontal (coreKey a) p) (e : horizontal (coreKey c) p) :
    Common (.inl a : VT S L k) (.inl b) (.inl c) (.inl d) := by
  rcases horizontalContact h e with eq|eq|eq
  · exact Or.inl (congrArg Sum.inl (core_eq eq (aU.trans cU.symm)))
  · exact Or.inr (Or.inr (Or.inl (congrArg Sum.inl (core_eq (s1.symm.trans eq) (bU.trans cU.symm)))))
  · exact Or.inr (Or.inl (congrArg Sum.inl (core_eq (eq.symm.trans s2) (aU.trans dU.symm))))

theorem spine_rib {a b : Core k} (aU : coreDown a=false) (bU : coreDown b=false)
    (s1 : coreKey a+1=coreKey b) (i : Fin k)
    {p : Point} (h : horizontal (coreKey a) p) (e : vertical (2*i.val+1) p) :
    Common (.inl a : VT S L k) (.inl b) (.inl (extraSupport i)) (.inl (center i)) := by
  rcases horizontalVertical h e with eq|eq
  · exact Or.inr (Or.inl (congrArg Sum.inl (core_eq eq.symm aU)))
  · exact Or.inr (Or.inr (Or.inr (congrArg Sum.inl (core_eq (s1.symm.trans eq.symm) bU))))

theorem spine_join {a b : Core k} (aU : coreDown a=false) (bU : coreDown b=false)
    (s1 : coreKey a+1=coreKey b) (t : T k)
    {p : Point} (h : horizontal (coreKey a) p) (e : link (slot t) p) :
    Common (.inl a : VT S L k) (.inl b) (.inl (ownerCore t)) (node S L t (kit S L t).port) := by
  obtain ⟨U,eq|eq⟩ := linkHorizontal e h
  · exact Or.inl (congrArg Sum.inl (core_eq eq.symm (aU.trans U.symm)))
  · exact Or.inr (Or.inr (Or.inl
      (congrArg Sum.inl (core_eq (s1.symm.trans eq.symm) (bU.trans U.symm)))))

theorem rib_rib (i j : Fin k)
    {p : Point} (h : vertical (2*i.val+1) p) (e : vertical (2*j.val+1) p) :
    Common (.inl (extraSupport i) : VT S L k) (.inl (center i)) (.inl (extraSupport j)) (.inl (center j)) := by
  have K := verticalContact h e
  have E : i=j := Fin.ext (by omega)
  subst j
  exact Or.inl rfl

theorem rib_join (i : Fin k) (t : T k)
    {p : Point} (h : vertical (2*i.val+1) p) (e : link (slot t) p) :
    Common (.inl (extraSupport i) : VT S L k) (.inl (center i))
      (.inl (ownerCore t)) (node S L t (kit S L t).port) := by
  have K := linkVertical e h
  cases b:coreDown (ownerCore t)
  · exact Or.inr (Or.inr (Or.inl (congrArg Sum.inl (core_eq K.symm b.symm))))
  · exact Or.inl (congrArg Sum.inl (core_eq K.symm b.symm))

theorem join_join (t u : T k) {p : Point} (h : link (slot t) p) (e : link (slot u) p) :
    Common (.inl (ownerCore t):VT S L k) (node S L t (kit S L t).port)
      (.inl (ownerCore u)) (node S L u (kit S L u).port) := by
  obtain ⟨key,down⟩ := linksContact h e
  exact Or.inl (congrArg Sum.inl (core_eq key down))

theorem join_inside (t u : T k) (a b : Fin (kit S L u).size) (ab : (kit S L u).G.Adj a b)
    {p : Point} (h : link (slot t) p)
    (e : Segment (positioned A B u a) (positioned A B u b) p) :
    Common (.inl (ownerCore t)) (node S L t (kit S L t).port) (node S L u a) (node S L u b) := by
  obtain ⟨E,P⟩ := localLink (local_segment A B u a b e) h
  have G := slot_injective k E
  subst u
  rw [P,←positioned_port A B t] at e
  by_cases ha : (kit S L t).port=a
  · exact Or.inr (Or.inr (Or.inl (congrArg (node S L t) ha)))
  · by_cases hb : (kit S L t).port=b
    · exact Or.inr (Or.inr (Or.inr (congrArg (node S L t) hb)))
    · exact False.elim (positioned_off A B t a b _ ab ha hb e)

theorem inside_inside (t u : T k)
    (a b : Fin (kit S L t).size) (c d : Fin (kit S L u).size)
    (ab : (kit S L t).G.Adj a b) (cd : (kit S L u).G.Adj c d) {p : Point}
    (h : Segment (positioned A B t a) (positioned A B t b) p)
    (e : Segment (positioned A B u c) (positioned A B u d) p) :
    Common (node S L t a) (node S L t b) (node S L u c) (node S L u d) := by
  classical
  have U := slot_injective k (localContact (local_segment A B t a b h) (local_segment A B u c d e))
  subst u
  by_contra Q
  have A1 : a≠c := fun T=>Q (Or.inl (congrArg (node S L t) T))
  have A2 : a≠d := fun T=>Q (Or.inr (Or.inl (congrArg (node S L t) T)))
  have B1 : b≠c := fun T=>Q (Or.inr (Or.inr (Or.inl (congrArg (node S L t) T))))
  have B2 : b≠d := fun T=>Q (Or.inr (Or.inr (Or.inr (congrArg (node S L t) T))))
  exact positioned_independent A B t a b c d ab cd A1 A2 B1 B2 ⟨p,h,e⟩

theorem common_of_meet {a b c d : VT S L k} (e1 : Shape S L k a b) (e2 : Shape S L k c d)
    {p : Point} (h1 : Segment (point A B a) (point A B b) p)
    (h2 : Segment (point A B c) (point A B d) p) : Common a b c d := by
  cases e1 <;> cases e2
  all_goals simp only [point_core,point_node] at h1 h2
  · exact spine_spine ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      (spine_segment _ _ h1 ‹_› ‹_› ‹_›) (spine_segment _ _ h2 ‹_› ‹_› ‹_›)
  · exact spine_rib ‹_› ‹_› ‹_› _ (spine_segment _ _ h1 ‹_› ‹_› ‹_›) (rib_segment _ h2)
  · exact spine_join ‹_› ‹_› ‹_› _ (spine_segment _ _ h1 ‹_› ‹_› ‹_›) (join_segment A B _ h2)
  · exact False.elim (noLocalHorizontal (local_segment A B _ _ _ h2) (spine_segment _ _ h1 ‹_› ‹_› ‹_›))
  · exact common_swap_edges (spine_rib ‹_› ‹_› ‹_› _ (spine_segment _ _ h2 ‹_› ‹_› ‹_›) (rib_segment _ h1))
  · exact rib_rib _ _ (rib_segment _ h1) (rib_segment _ h2)
  · exact rib_join _ _ (rib_segment _ h1) (join_segment A B _ h2)
  · exact False.elim (noLocalVertical (local_segment A B _ _ _ h2) (rib_segment _ h1))
  · exact common_swap_edges (spine_join ‹_› ‹_› ‹_› _ (spine_segment _ _ h2 ‹_› ‹_› ‹_›) (join_segment A B _ h1))
  · exact common_swap_edges (rib_join _ _ (rib_segment _ h2) (join_segment A B _ h1))
  · exact join_join _ _ (join_segment A B _ h1) (join_segment A B _ h2)
  · exact join_inside A B _ _ _ _ ‹_› (join_segment A B _ h1) h2
  · exact False.elim (noLocalHorizontal (local_segment A B _ _ _ h1) (spine_segment _ _ h2 ‹_› ‹_› ‹_›))
  · exact False.elim (noLocalVertical (local_segment A B _ _ _ h1) (rib_segment _ h2))
  · exact common_swap_edges (join_inside A B _ _ _ _ ‹_› (join_segment A B _ h2) h1)
  · exact inside_inside A B _ _ _ _ _ _ ‹_› ‹_› h1 h2

include A B in
theorem graft_drawing (k : ℕ) : PlanarTheorem.HasIndependentEdgeDrawing (net S L k) := by
  refine ⟨point A B,?_⟩
  intro a b c d ab cd ac ad bc bd bad
  obtain ⟨p,h1,h2⟩ := bad
  have P : Common a b c d := by
    rcases shape ab with e|e <;> rcases shape cd with f|f
    · exact common_of_meet A B e f h1 h2
    · exact common_swap_right (common_of_meet A B e f h1 ((segment_swap _ _ _).mp h2))
    · exact common_swap_left (common_of_meet A B e f ((segment_swap _ _ _).mp h1) h2)
    · exact common_swap_left (common_swap_right (common_of_meet A B e f ((segment_swap _ _ _).mp h1) ((segment_swap _ _ _).mp h2)))
  rcases P with h|h|h|h
  · exact ac h
  · exact ad h
  · exact bc h
  · exact bd h

#print axioms graft_drawing
end CubicAttachment.GraftDrawing
