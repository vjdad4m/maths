import ChainGraph
import ChainStrip

/-! A straight-line plane drawing of every member of the port-spliced chain.
Closed board slabs alternate with open gaps. A link interior lies strictly
in a gap, and the two links in each gap have different constant heights. -/
namespace ChainPlanar
open Finset SimpleGraph PlanarSaturation ChainGraph
abbrev P := PlanarSaturation.Point
abbrev Seg := PlanarSaturation.Segment

def mix (a b : P) (r : ℝ) : P := ((1-r)*a.1+r*b.1,(1-r)*a.2+r*b.2)
def interior (a b p : P) : Prop := ∃ r : ℝ, 0<r ∧ r<1 ∧ p=mix a b r
private theorem interior_seg {a b p : P} (h : interior a b p) : Seg a b p := by
  obtain ⟨r,hr,hr',he⟩ := h; exact ⟨r,hr.le,hr'.le,he⟩
private theorem interior_swap {a b p : P} (h : interior a b p) : interior b a p := by
  obtain ⟨r,h₁,h₂,rfl⟩ := h
  exact ⟨1-r,by linarith,by linarith,by apply Prod.ext <;> dsimp [mix] <;> ring⟩
private theorem seg_cases {a b p : P} (h : Seg a b p) : p=a ∨ p=b ∨ interior a b p := by
  obtain ⟨r,h₁,h₂,he⟩ := h
  change p=mix a b r at he
  by_cases h0 : r=0
  · left; simpa [h0,mix] using he
  by_cases h1 : r=1
  · right; left; simpa [h1,mix] using he
  exact Or.inr (Or.inr ⟨r,by grind,by grind,he⟩)
private theorem interior_not_left {a b p : P} (ne : a≠b) (h : interior a b p) : p≠a := by
  obtain ⟨r,hr,_,rfl⟩ := h; intro eq
  have x := congrArg Prod.fst eq; have y := congrArg Prod.snd eq
  change (1-r)*a.1+r*b.1=a.1 at x
  change (1-r)*a.2+r*b.2=a.2 at y
  apply ne; apply Prod.ext
  · exact (mul_left_cancel₀ (ne_of_gt hr) (show r*a.1=r*b.1 by linarith))
  · exact (mul_left_cancel₀ (ne_of_gt hr) (show r*a.2=r*b.2 by linarith))

def X (i : ℕ) : ℝ := 20000*i
def shift (i : ℕ) (p : P) : P := (X i+p.1,p.2)
def place {t : ℕ} (x : Vert t) : P := shift x.1.val (ChainStrip.pos x.2)
private theorem shift_inj (i : ℕ) : Function.Injective (shift i) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ hh
  simpa [shift] using hh
private theorem shift_mix (i : ℕ) (a b : P) (r : ℝ) :
    mix (shift i a) (shift i b) r=shift i (mix a b r) := by
  apply Prod.ext <;> dsimp [mix,shift]; ring
private theorem sep {i j : ℕ} (h : i<j) : X i+20000≤X j := by
  have hh : (i:ℝ)+1≤j := by exact_mod_cast h
  unfold X; linarith
private theorem place_bounds {t} (x : Vert t) :
    X x.1.val ≤ (place x).1 ∧ (place x).1 ≤ X x.1.val+17750 := by
  have := ChainStrip.x_bounds x.2
  dsimp [place,shift]; grind
private theorem slab_unique {i j : ℕ} {u : ℝ}
    (h₁ : X i≤u ∧ u≤X i+17750) (h₂ : X j≤u ∧ u≤X j+17750) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have := sep h; linarith
  · exact h
  · have := sep h; linarith
private theorem gap_not_slab {i j : ℕ} {u : ℝ}
    (h₁ : X i+17750<u ∧ u<X (i+1)) (h₂ : X j≤u ∧ u≤X j+17750) : False := by
  by_cases h : j≤i
  · have h' : (j:ℝ)≤i := by exact_mod_cast h
    dsimp [X] at *; linarith
  · have h' : ((i+1:ℕ):ℝ)≤j := by exact_mod_cast (show i+1≤j by omega)
    dsimp [X] at *; linarith
private theorem gap_unique {i j : ℕ} {u : ℝ}
    (h₁ : X i+17750<u ∧ u<X (i+1)) (h₂ : X j+17750<u ∧ u<X (j+1)) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have := sep h
    simp [X,Nat.cast_add] at *; linarith
  · exact h
  · have := sep h
    simp [X,Nat.cast_add] at *; linarith
theorem place_injective (t : ℕ) : Function.Injective (@place t) := by
  intro x y he
  have b := place_bounds x; rw [he] at b
  have idx : x.1=y.1 := Fin.ext (slab_unique b (place_bounds y))
  apply Prod.ext idx
  apply ChainStrip.explicit_planar_drawing.1
  apply shift_inj y.1.val
  change shift x.1.val (ChainStrip.pos x.2)=shift y.1.val (ChainStrip.pos y.2) at he
  simpa only [idx] using he

/-- A board edge or an oriented (left-to-right) gap edge; the former includes
both cap lines even on boards where the graph omits those cap lines. -/
inductive Piece (t : ℕ)
| board (i : Fin t) (e : E)
| gap (i j : Fin t) (h : i.val+1=j.val) (row : Bool)
def left {t} : Piece t → Vert t
| .board i e => (i,(endsPair e).1)
| .gap i _ _ row => (i,if row then 5 else 8)
def right {t} : Piece t → Vert t
| .board i e => (i,(endsPair e).2)
| .gap _ j _ row => (j,if row then 9 else 14)
def Aligned {W : Type*} (x y a b : W) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)
private theorem pair_align {u v a b : V} (hab : a≠b) (h : ({a,b}:Finset V)={u,v}) :
    Aligned u v a b := by
  have ha : a∈({u,v}:Finset V) := h ▸ mem_insert_self ..
  have hb : b∈({u,v}:Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at ha hb
  unfold Aligned; grind

theorem classify {t : ℕ} {x y : Vert t} (h : (chain t).Adj x y) :
    ∃ b : Piece t, Aligned x y (left b) (right b) := by
  rcases x with ⟨i,u⟩; rcases y with ⟨j,v⟩
  rcases h with ⟨idx,e,_,_,hp⟩|h
  · change i=j at idx; subst j
    rcases pair_align (distinct_ends e) hp with hh|hh
    · exact ⟨.board i e,Or.inl ⟨Prod.ext rfl hh.1,Prod.ext rfl hh.2⟩⟩
    · exact ⟨.board i e,Or.inr ⟨Prod.ext rfl hh.1,Prod.ext rfl hh.2⟩⟩
  by_cases h9 : u=9
  · subst u; by_cases hz : 0<i.val
    · simp [patch,hz] at h; obtain ⟨h₁,rfl⟩ := h
      refine ⟨.gap j i ?_ true,Or.inr ⟨rfl,rfl⟩⟩
      have := congrArg Fin.val h₁; dsimp at this; omega
    · simp [patch,hz] at h; obtain ⟨rfl,rfl⟩ := h
      exact ⟨.board i 18,Or.inl ⟨rfl,rfl⟩⟩
  by_cases h14 : u=14
  · subst u; by_cases hz : 0<i.val
    · simp [patch,hz] at h; obtain ⟨h₁,rfl⟩ := h
      refine ⟨.gap j i ?_ false,Or.inr ⟨rfl,rfl⟩⟩
      have := congrArg Fin.val h₁; dsimp at this; omega
    · simp [patch,hz] at h; obtain ⟨rfl,rfl⟩ := h
      exact ⟨.board i 18,Or.inr ⟨rfl,rfl⟩⟩
  by_cases h5 : u=5
  · subst u; by_cases hz : i.val+1<t
    · simp [patch,hz] at h; obtain ⟨h₁,rfl⟩ := h
      exact ⟨.gap i j (congrArg Fin.val h₁) true,Or.inl ⟨rfl,rfl⟩⟩
    · simp [patch,hz] at h; obtain ⟨rfl,rfl⟩ := h
      exact ⟨.board i 13,Or.inl ⟨rfl,rfl⟩⟩
  by_cases h8 : u=8
  · subst u; by_cases hz : i.val+1<t
    · simp [patch,hz] at h; obtain ⟨h₁,rfl⟩ := h
      exact ⟨.gap i j (congrArg Fin.val h₁) false,Or.inl ⟨rfl,rfl⟩⟩
    · simp [patch,hz] at h; obtain ⟨rfl,rfl⟩ := h
      exact ⟨.board i 13,Or.inr ⟨rfl,rfl⟩⟩
  simp [patch,h9,h14,h5,h8] at h
def InPiece {t : ℕ} (b : Piece t) (p : P) := interior (place (left b)) (place (right b)) p

private theorem board_pull {t : ℕ} {i : Fin t} {e : E} {p : P} (h : InPiece (.board i e) p) :
    ∃ z, p=shift i.val z ∧ interior (ChainStrip.pos (endsPair e).1) (ChainStrip.pos (endsPair e).2) z := by
  obtain ⟨r,h₁,h₂,he⟩ := h
  exact ⟨_,he.trans (shift_mix _ _ _ _),r,h₁,h₂,rfl⟩

private theorem board_bounds {t} {i : Fin t} {e : E} {p : P} (h : InPiece (.board i e) p) :
    X i.val ≤ p.1 ∧ p.1 ≤ X i.val+17750 := by
  obtain ⟨z,rfl,r,h₁,h₂,rfl⟩ := board_pull h
  let a := (ChainStrip.pos (endsPair e).1).1
  let b := (ChainStrip.pos (endsPair e).2).1
  have ha : 0≤a ∧ a≤17750 := ChainStrip.x_bounds _
  have hb : 0≤b ∧ b≤17750 := ChainStrip.x_bounds _
  change X i.val ≤ X i.val+((1-r)*a+r*b) ∧ X i.val+((1-r)*a+r*b) ≤ X i.val+17750
  constructor
  · linarith [mul_nonneg (by linarith : 0≤1-r) ha.1,mul_nonneg h₁.le hb.1]
  · nlinarith [mul_nonneg (by linarith : 0≤1-r) (sub_nonneg.mpr ha.2),mul_nonneg h₁.le (sub_nonneg.mpr hb.2)]

private def height (row : Bool) : ℝ := if row then 17750 else 0
private theorem ports_l (row : Bool) : ChainStrip.pos (if row then 5 else 8) = (17750,height row) := by
  have h8 : ChainStrip.posZ 8=(17750,0) := by decide
  have h5 : ChainStrip.posZ 5=(17750,17750) := by decide
  cases row <;> simp [ChainStrip.pos,height,h8,h5]
private theorem ports_r (row : Bool) : ChainStrip.pos (if row then 9 else 14) = (0,height row) := by
  have h14 : ChainStrip.posZ 14=(0,0) := by decide
  have h9 : ChainStrip.posZ 9=(0,17750) := by decide
  cases row <;> simp [ChainStrip.pos,height,h14,h9]
private theorem gap_coords {t} {i j : Fin t} {h : i.val+1=j.val} {row : Bool} {p : P}
    (hp : InPiece (.gap i j h row) p) :
    (X i.val+17750<p.1 ∧ p.1<X (i.val+1)) ∧ p.2=height row := by
  obtain ⟨r,hr,hr',he⟩ := hp
  change p=mix (shift i.val (ChainStrip.pos (if row then 5 else 8)))
    (shift j.val (ChainStrip.pos (if row then 9 else 14))) r at he
  rw [ports_l,ports_r,←h] at he
  subst p
  dsimp [mix,shift,X]
  simp only [Nat.cast_add,Nat.cast_one]
  constructor
  · constructor <;> nlinarith
  · ring

private theorem board_vertex_off {e : E} {v : V}
    (h : interior (ChainStrip.pos (endsPair e).1) (ChainStrip.pos (endsPair e).2) (ChainStrip.pos v)) :
    False := by
  have ne : ChainStrip.pos (endsPair e).1 ≠ ChainStrip.pos (endsPair e).2 :=
    fun he => distinct_ends e (ChainStrip.explicit_planar_drawing.1 he)
  by_cases hv : v∈ends e
  · rcases (by simpa [ends] using hv : v=(endsPair e).1 ∨ v=(endsPair e).2) with rfl|rfl
    · exact interior_not_left ne h rfl
    · exact interior_not_left ne.symm (interior_swap h) rfl
  · exact ChainStrip.explicit_planar_drawing.2.1 e v hv (interior_seg h)

theorem vertex_off {t} (b : Piece t) (v : Vert t) (h : InPiece b (place v)) : False := by
  cases b with
  | gap i j he row => exact gap_not_slab (gap_coords h).1 (place_bounds v)
  | board i e =>
    obtain ⟨z,eq,hz⟩ := board_pull h
    have ind : v.1.val=i.val := slab_unique (place_bounds v) (board_bounds h)
    change shift v.1.val (ChainStrip.pos v.2)=shift i.val z at eq
    rw [ind] at eq
    rw [←shift_inj _ eq] at hz
    exact board_vertex_off hz

theorem pieces_unique {t} (a b : Piece t) (p : P) (ha : InPiece a p) (hb : InPiece b p) : a=b := by
  cases a with
  | board i e =>
    cases b with
    | gap j k h row => exact (gap_not_slab (gap_coords hb).1 (board_bounds ha)).elim
    | board j f =>
      have eq : i=j := Fin.ext (slab_unique (board_bounds ha) (board_bounds hb))
      subst j
      by_cases hef : e=f
      · rw [hef]
      · obtain ⟨u,hpu,hu⟩ := board_pull ha
        obtain ⟨v,hpv,hv⟩ := board_pull hb
        have eq := shift_inj _ (hpu.symm.trans hpv)
        subst v
        obtain ⟨w,_,_,hpw⟩ := ChainStrip.drawing_edges e f hef u (interior_seg hu) (interior_seg hv)
        rw [hpw] at hu; exact (board_vertex_off hu).elim
  | gap i j hij r =>
    cases b with
    | board k e => exact (gap_not_slab (gap_coords ha).1 (board_bounds hb)).elim
    | gap k l hkl s =>
      obtain ⟨xa,ya⟩ := gap_coords ha
      obtain ⟨xb,yb⟩ := gap_coords hb
      have ei : i=k := Fin.ext (gap_unique xa xb)
      subst k
      have ej : j=l := Fin.ext (hij.symm.trans hkl)
      subst l
      have heights := ya.symm.trans yb
      have er : r=s := by cases r <;> cases s <;> simp_all [height]
      subst s; rfl

/-- Adjacency-native straight-line planarity: every actual edge is represented,
nonincident vertices miss edges, and unequal unoriented edges meet at a common
endpoint only. -/
def StraightLinePlanar {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ f : W → P, Function.Injective f ∧
  (∀ x y z, H.Adj x y → Seg (f x) (f y) (f z) → z=x ∨ z=y) ∧
  (∀ x y u v p, H.Adj x y → H.Adj u v → ¬Aligned x y u v →
    Seg (f x) (f y) p → Seg (f u) (f v) p →
    ∃ z, (z=x ∨ z=y) ∧ (z=u ∨ z=v) ∧ p=f z)

theorem chain_planar (t : ℕ) : StraightLinePlanar (chain t) := by
  have endpoint (x y v : Vert t) (adj : (chain t).Adj x y) (h : Seg (place x) (place y) (place v)) :
      v=x ∨ v=y := by
    rcases seg_cases h with hp|hp|hp
    · exact Or.inl (place_injective t hp)
    · exact Or.inr (place_injective t hp)
    · obtain ⟨b,ori⟩ := classify adj
      rcases ori with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (vertex_off b v hp).elim
      · exact (vertex_off b v (interior_swap hp)).elim
  refine ⟨place,place_injective t,endpoint,?_⟩
  intro x y u v p xy uv neq h₁ h₂
  rcases seg_cases h₁ with rfl|rfl|hi
  · exact ⟨x,Or.inl rfl,endpoint u v x uv h₂,rfl⟩
  · exact ⟨y,Or.inr rfl,endpoint u v y uv h₂,rfl⟩
  rcases seg_cases h₂ with rfl|rfl|hj
  · exact ⟨u,endpoint x y u xy h₁,Or.inl rfl,rfl⟩
  · exact ⟨v,endpoint x y v xy h₁,Or.inr rfl,rfl⟩
  obtain ⟨a,oa⟩ := classify xy
  obtain ⟨b,ob⟩ := classify uv
  have ha : InPiece a p := by
    rcases oa with h|h
    · simpa only [InPiece,←h.1,←h.2] using hi
    · simpa only [InPiece,←h.1,←h.2] using interior_swap hi
  have hb : InPiece b p := by
    rcases ob with h|h
    · simpa only [InPiece,←h.1,←h.2] using hj
    · simpa only [InPiece,←h.1,←h.2] using interior_swap hj
  have he := pieces_unique a b p ha hb; subst b
  exact (neq (by unfold Aligned at *; grind)).elim

#print axioms chain_planar
end ChainPlanar
