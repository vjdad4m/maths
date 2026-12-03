import ForkBridgeCertificates
import AttachmentDrawing

/-! Normalize an anchored piece and place two pieces in separated boxes. -/
namespace CubicAttachment.BranchAssembly
open PlaneDiagram PlanarCertificates OrientationGeometry SimpleGraph Finset
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

structure RootDraw {V : Type*} (G : SimpleGraph V) (p : V) where
  pos : V→Point
  ok : IndependentDrawing G pos
  off : OffEdges G pos
  portZero : pos p=(0,0)
  portUnique : ∀ a,pos a=pos p→a=p
  horiz : ∀ a,-1≤(pos a).1 ∧ (pos a).1≤1
  above : ∀ a,0≤(pos a).2

theorem port_unique_of_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) (pos : V→Point)
    (off : OffEdges G pos) (degree : ∀ a,2≤G.degree a)
    (a : V) (e : pos a=pos p) : a=p := by
  by_contra no
  have someOther : ∃ b,G.Adj a b ∧ b≠p := by
    by_contra! h
    have S : G.neighborFinset a⊆{p} := by
      intro x hx
      exact mem_singleton.mpr (h x ((G.mem_neighborFinset _ _).mp hx))
    have D := card_le_card S
    rw [G.card_neighborFinset_eq_degree,card_singleton] at D
    have l := degree a
    omega
  obtain ⟨b,ab,bp⟩ := someOther
  have H : Segment (pos a) (pos b) (pos a) := ⟨0,by norm_num,by norm_num,by
    change pos a=((1-(0:ℝ))*(pos a).1+0*(pos b).1,(1-(0:ℝ))*(pos a).2+0*(pos b).2)
    simp⟩
  exact off a b p ab (fun h=>no h.symm) bp.symm (e ▸ H)

noncomputable def RootDraw.fromKit {K : Kit} (D : DrawnKit K) : RootDraw K.G K.port where
  pos v := aff 0 0 (1/20000) 1 (D.point v)
  ok := aff_independent D.ok _ _ (by norm_num) (by norm_num)
  off := aff_off D.off _ _ (by norm_num) (by norm_num)
  portZero := by simp [aff,D.port0]
  portUnique := fun a e =>
    port_unique_of_degree K.G K.port _ (aff_off D.off _ _ (by norm_num) (by norm_num))
      (fun v=>by rw [K.deg]; split <;> decide) a e
  horiz := fun v=>by
    have h:=D.horiz v
    dsimp [aff]
    constructor <;> linarith [h.1,h.2]
  above := fun v=>by simpa [aff] using D.above v

theorem x_le {a b x : Point} {v : ℝ} (h : Segment a b x) (ha : a.1≤v) (hb : b.1≤v) : x.1≤v :=
  (segment_x_bounds h (min_le_left _ _) (min_le_right _ _) ha hb).2
theorem x_ge {a b x : Point} {v : ℝ} (h : Segment a b x) (ha : v≤a.1) (hb : v≤b.1) : v≤x.1 :=
  (segment_x_bounds h ha hb (le_max_left _ _) (le_max_right _ _)).1
theorem y_le {a b x : Point} {v : ℝ} (h : Segment a b x) (ha : a.2≤v) (hb : b.2≤v) : x.2≤v :=
  (segment_y_bounds h (min_le_left _ _) (min_le_right _ _) ha hb).2
theorem y_ge {a b x : Point} {v : ℝ} (h : Segment a b x) (ha : v≤a.2) (hb : v≤b.2) : v≤x.2 :=
  (segment_y_bounds h ha hb (le_max_left _ _) (le_max_right _ _)).1

variable {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V} {p : U} {q : V}
variable (A : RootDraw G p) (B : RootDraw H q)

noncomputable def pxLeft (a : U) : Point := aff (-2/3) 1 (1/3) 1 (A.pos a)
noncomputable def pxRight (a : V) : Point := aff (2/3) 1 (1/3) 1 (B.pos a)
noncomputable def forkPos : ForkV U V→Point
  | none => (0,0)
  | .some (.inl u) => pxLeft A u
  | .some (.inr v) => pxRight B v

theorem left_box (u : U) : -1≤(pxLeft A u).1 ∧ (pxLeft A u).1≤ -(1:ℝ)/3 ∧ 1≤(pxLeft A u).2 := by
  have x := A.horiz u
  have y := A.above u
  dsimp [pxLeft,aff]
  exact ⟨by linarith [x.1],by linarith [x.2],by linarith⟩
theorem right_box (v : V) : (1:ℝ)/3≤(pxRight B v).1 ∧ (pxRight B v).1≤1 ∧ 1≤(pxRight B v).2 := by
  have x := B.horiz v
  have y := B.above v
  dsimp [pxRight,aff]
  exact ⟨by linarith [x.1],by linarith [x.2],by linarith⟩

theorem left_port : pxLeft A p=(-2/3,1) := by simp [pxLeft,aff,A.portZero]
theorem right_port : pxRight B q=(2/3,1) := by simp [pxRight,aff,B.portZero]

theorem left_port_unique (a : U) (h : pxLeft A a=pxLeft A p) : a=p :=
  A.portUnique a (aff_injective _ _ (by norm_num) (by norm_num) h)
theorem right_port_unique (a : V) (h : pxRight B a=pxRight B q) : a=q :=
  B.portUnique a (aff_injective _ _ (by norm_num) (by norm_num) h)

theorem left_seg_bounds {a b : U} {x : Point} (h : Segment (pxLeft A a) (pxLeft A b) x) :
    x.1≤ -(1:ℝ)/3 ∧ 1≤x.2 :=
  ⟨x_le h (left_box A a).2.1 (left_box A b).2.1,y_ge h (left_box A a).2.2 (left_box A b).2.2⟩
theorem right_seg_bounds {a b : V} {x : Point} (h : Segment (pxRight B a) (pxRight B b) x) :
    (1:ℝ)/3≤x.1 ∧ 1≤x.2 :=
  ⟨x_ge h (right_box B a).1 (right_box B b).1,y_ge h (right_box B a).2.2 (right_box B b).2.2⟩

theorem left_link {x : Point} (h : Segment (0,0) (pxLeft A p) x) : x.1≤0 ∧ x.2≤1 := by
  rw [left_port] at h
  exact ⟨x_le h (by norm_num) (by norm_num),y_le h (by norm_num) (by norm_num)⟩
theorem right_link {x : Point} (h : Segment (0,0) (pxRight B q) x) : 0≤x.1 ∧ x.2≤1 := by
  rw [right_port] at h
  exact ⟨x_ge h (by norm_num) (by norm_num),y_le h (by norm_num) (by norm_num)⟩

theorem left_end {x : Point} (h : Segment (0,0) (pxLeft A p) x) (h1 : x.2=1) : x=pxLeft A p := by
  apply y_at_b h
  · rw [left_port]; norm_num
  · simpa [left_port] using h1
theorem right_end {x : Point} (h : Segment (0,0) (pxRight B q) x) (h1 : x.2=1) : x=pxRight B q := by
  apply y_at_b h
  · rw [right_port]; norm_num
  · simpa [right_port] using h1

#print axioms RootDraw.fromKit
end CubicAttachment.BranchAssembly
