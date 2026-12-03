import SixTwoExitRegion

/-! Normalize attachment endpoints in local models of cubic regions. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {B : Finset V}

theorem boundary_of_outside (x : (B : Set V)) {y : V} (outside : y∉B)
    (adj : G.Adj x.val y) : y∈boundary G B x.val :=
  mem_sdiff.mpr ⟨(G.mem_neighborFinset x.val y).mpr adj,outside⟩

theorem port_of_outside {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (cub : ∀ a,G.degree a=3) (F : G.induce (B : Set V) ≃g H)
    (min2 : ∀ w,2≤H.degree w) (x : (B : Set V)) {y : V} (outside : y∉B)
    (adj : G.Adj x.val y) : H.degree (F x)=2 := by
  have h := (SixTwoExit.boundary_add_induced_degree G B x).trans (cub x.val)
  have lo := min2 (F x)
  have sz := card_pos.mpr ⟨y,boundary_of_outside G x outside adj⟩
  rw [←F.degree_eq x] at h
  omega

theorem any_single_port {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (cub : ∀ a,G.degree a=3) (F : G.induce (B : Set V) ≃g H)
    {p : W} [DecidableEq W] (profile : ∀ w,H.degree w=if w=p then 2 else 3)
    (x : (B : Set V)) {y : V} (outside : y∉B) (adj : G.Adj x.val y) : F x=p := by
  have min2 (w) : 2≤H.degree w := by rw [profile]; split <;> decide
  have eq := port_of_outside G H cub F min2 x outside adj
  rw [profile] at eq
  by_contra h
  simp [h] at eq

private theorem six_profile : ∀ w : SixTwoExit.V,
    (SixTwoExit.model 62).degree w=if w=1∨w=4 then 2 else 3 := by decide
private def swap : SixTwoExit.V→SixTwoExit.V := ![2,4,0,5,1,3]
private theorem swap_injective : Function.Injective swap := by decide
private theorem swap_adj : ∀ a b,(SixTwoExit.model 62).Adj (swap a) (swap b) ↔
    (SixTwoExit.model 62).Adj a b := by decide
private noncomputable def swapIso : SixTwoExit.model 62 ≃g SixTwoExit.model 62 where
  toEquiv := Equiv.ofBijective swap ⟨swap_injective,Finite.surjective_of_injective swap_injective⟩
  map_rel_iff' := swap_adj _ _

theorem ordered_six_ports (cub : ∀ a,G.degree a=3)
    (F : G.induce (B : Set V) ≃g SixTwoExit.model 62)
    (x y : (B : Set V)) {w z : V} (wo : w∉B) (zo : z∉B) (dif : w≠z)
    (wx : G.Adj x.val w) (yz : G.Adj y.val z) :
    ∃ J : G.induce (B : Set V) ≃g SixTwoExit.model 62,J x=4 ∧ J y=1 := by
  let H := SixTwoExit.model 62
  have min2 (a : SixTwoExit.V) : 2≤H.degree a := by
    change 2≤(SixTwoExit.model 62).degree a
    rw [six_profile]
    split <;> decide
  have px := port_of_outside G H cub F min2 x wo wx
  have py := port_of_outside G H cub F min2 y zo yz
  have xy : x≠y := by
    rintro rfl
    have sub : ({w,z} : Finset V)⊆boundary G B x.val := by
      intro a h
      rcases mem_insert.mp h with rfl|h
      · exact boundary_of_outside G x wo wx
      · obtain rfl := mem_singleton.mp h
        exact boundary_of_outside G x zo yz
    have bound := card_le_card sub
    rw [card_pair dif] at bound
    have sz := (SixTwoExit.boundary_add_induced_degree G B x).trans (cub x.val)
    rw [←F.degree_eq x,px] at sz
    omega
  have at_port (a : (B : Set V)) (e : H.degree (F a)=2) : F a=1∨F a=4 := by
    change (SixTwoExit.model 62).degree (F a)=2 at e
    rw [six_profile] at e
    by_contra n
    simp [n] at e
  have ne := fun q=>xy (F.injective q)
  rcases at_port x px with x1|x4
  · have y4 := (at_port y py).resolve_left (fun y1=>ne (x1.trans y1.symm))
    exact ⟨F.trans swapIso,by change swap (F x)=4; rw [x1]; rfl,
      by change swap (F y)=1; rw [y4]; rfl⟩
  · have y1 := (at_port y py).resolve_right (fun y4=>ne (x4.trans y4.symm))
    exact ⟨F,x4,y1⟩

#print axioms any_single_port
#print axioms ordered_six_ports
end CubicAttachment.BridgeWeight
