import StraightSegmentLayout
import PlanarComponentBand

open Finset SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (L : ∀ C : G.ConnectedComponent,SegmentLayout C.toSimpleGraph)

noncomputable def pieceRaw (v : V) : Plane := (L (G.connectedComponentMk v)).point ⟨v,rfl⟩

theorem pieceRaw_read (C : G.ConnectedComponent) (v : C.supp) :
    pieceRaw G L v.val=(L C).point v := by
  obtain ⟨v,hv⟩ := v
  have eq := (C.mem_supp_iff v).mp hv
  subst C
  rfl

noncomputable def pieceRadius : ℝ := 1+∑ v, |(pieceRaw G L v).1|

theorem pieceRadius_pos : 0<pieceRadius G L := by
  have h : 0≤∑ v, |(pieceRaw G L v).1| := Finset.sum_nonneg fun _ _=>abs_nonneg _
  unfold pieceRadius
  linarith

theorem pieceRaw_x_lt (v : V) : |(pieceRaw G L v).1|<pieceRadius G L := by
  have m : |(pieceRaw G L v).1|≤∑ z, |(pieceRaw G L z).1| :=
    Finset.single_le_sum (f:=fun z=>|(pieceRaw G L z).1|) (fun i _=>abs_nonneg _) (mem_univ v)
  unfold pieceRadius
  linarith

noncomputable def placeBand (r : ℝ) (b : ℕ) (p : Plane) : Plane :=
  ((b:ℝ)+(p.1+r)/(2*r),p.2)

theorem placeBand_inj {r : ℝ} (rp : 0<r) (b : ℕ) : Function.Injective (placeBand r b) := by
  intro p q eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  change (b:ℝ)+(p.1+r)/(2*r)=(b:ℝ)+(q.1+r)/(2*r) at x
  have e : (p.1+r)/(2*r)=(q.1+r)/(2*r) := by linarith only [x]
  have z : (2*r:ℝ)≠0 := by positivity
  field_simp [z] at e
  exact Prod.ext (by linarith only [e]) y

theorem placeBand_mix (r : ℝ) (b : ℕ) (p q : Plane) (s : ℝ) :
    planeMix (placeBand r b p) (placeBand r b q) s=placeBand r b (planeMix p q s) := by
  apply Prod.ext
  · simp only [placeBand,planeMix]
    rw [add_div,add_div,add_div]
    ring
  · rfl

noncomputable def gluedPoint (v : V) : Plane :=
  placeBand (pieceRadius G L) (componentBand G (G.connectedComponentMk v)) (pieceRaw G L v)

theorem gluedPoint_read (C : G.ConnectedComponent) (v : C.supp) :
    gluedPoint G L v.val=placeBand (pieceRadius G L) (componentBand G C) ((L C).point v) := by
  unfold gluedPoint
  rw [(C.mem_supp_iff v.val).mp v.property,pieceRaw_read G L C v]

theorem gluedPoint_in_band (v : V) :
    (componentBand G (G.connectedComponentMk v):ℝ)≤(gluedPoint G L v).1 ∧
      (gluedPoint G L v).1<((componentBand G (G.connectedComponentMk v)+1:ℕ):ℝ) := by
  let r := pieceRadius G L
  let x := (pieceRaw G L v).1
  let b := componentBand G (G.connectedComponentMk v)
  have rp : 0<r := pieceRadius_pos G L
  obtain ⟨lo,hi⟩ := abs_lt.mp (pieceRaw_x_lt G L v)
  change -r<x at lo
  change x<r at hi
  change (b:ℝ)≤(b:ℝ)+(x+r)/(2*r) ∧ (b:ℝ)+(x+r)/(2*r)<((b+1:ℕ):ℝ)
  have dl : 0≤(x+r)/(2*r) := div_nonneg (by linarith only [lo]) (by positivity)
  have dt : (x+r)/(2*r)<1 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [hi])
  rw [Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

end LapComplement
