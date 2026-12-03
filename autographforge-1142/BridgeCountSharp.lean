import BridgeCountConstructions
import BridgeCountWeight
import ForkDrawing
import JoinDrawing
import FifteenBridgeWitness
import UnrestrictedBridgeWitness
import CanonicalCubeDrawing

/-! Both general bridge-count lower bounds are attained for every k. -/
namespace CubicAttachment.BranchAssembly
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 6000000

private def uSide (a : UnrestrictedBridge.V) : Bool := decide (a.val<6)
private def pSide (a : FifteenBridge.V) : Bool := decide (a.val<6)

private theorem uCut : EdgeCut UnrestrictedBridge.G s((3:UnrestrictedBridge.V),(12:UnrestrictedBridge.V)) := by
  refine ⟨(3:UnrestrictedBridge.V),(12:UnrestrictedBridge.V),rfl,by decide,uSide,by decide,?_⟩
  decide

private theorem pCut : EdgeCut FifteenBridge.G s((3:FifteenBridge.V),(14:FifteenBridge.V)) := by
  refine ⟨(3:FifteenBridge.V),(14:FifteenBridge.V),rfl,by decide,pSide,by decide,?_⟩
  decide

def smallUnrestricted : BranchPack := ofKit Prisms.p0 ∅ (by simp)
def oddUnrestricted : BranchPack :=
  ofKit UnrestrictedBridge.kit {s((3:UnrestrictedBridge.V),(12:UnrestrictedBridge.V))}
    (by intro e h; obtain rfl := mem_singleton.mp h; exact uCut)

def smallPlanar : BranchPack := ofKit Prisms.p1 ∅ (by simp)
def oddPlanar : BranchPack :=
  ofKit FifteenBridge.kit {s((3:FifteenBridge.V),(14:FifteenBridge.V))}
    (by intro e h; obtain rfl := mem_singleton.mp h; exact pCut)

private theorem smallU_size : smallUnrestricted.size=7 := by rw [smallUnrestricted,ofKit_size]; rfl
private theorem oddU_size : oddUnrestricted.size=13 := by rw [oddUnrestricted,ofKit_size]; rfl
private theorem smallU_count : smallUnrestricted.count=0 := rfl
private theorem oddU_count : oddUnrestricted.count=1 := rfl

private theorem smallP_size : smallPlanar.size=9 := by rw [smallPlanar,ofKit_size]; rfl
private theorem oddP_size : oddPlanar.size=15 := by rw [oddPlanar,ofKit_size]; rfl
private theorem smallP_count : smallPlanar.count=0 := rfl
private theorem oddP_count : oddPlanar.count=1 := rfl

private theorem close_card (A B : BranchPack) : Fintype.card (close A B).V=A.size+B.size := by
  change Fintype.card (A.V⊕B.V)=Fintype.card A.V+Fintype.card B.V
  rw [Fintype.card_sum]

theorem unrestricted_attains_with_ambient (k : ℕ) :
    ∃ R : Realization (7+4*k+2*(k%2)) k,Fintype.card R.V=(7+4*k+2*(k%2))+7 := by
  let n := k/2
  by_cases h : k%2=0
  · let A := iterate smallUnrestricted smallUnrestricted n
    have sz : A.size=7+4*k+2*(k%2) := by
      change (iterate smallUnrestricted smallUnrestricted n).size=_
      rw [iterate_size,smallU_size]
      dsimp [n]
      omega
    have count : A.count=k := by
      change (iterate smallUnrestricted smallUnrestricted n).count=_
      rw [iterate_count,smallU_count]
      dsimp [n]
      omega
    rw [←sz,←count]
    exact ⟨close A smallUnrestricted,by rw [close_card,smallU_size]⟩
  · let A := iterate oddUnrestricted smallUnrestricted n
    have sz : A.size=7+4*k+2*(k%2) := by
      change (iterate oddUnrestricted smallUnrestricted n).size=_
      rw [iterate_size,oddU_size,smallU_size]
      dsimp [n]
      omega
    have count : A.count=k := by
      change (iterate oddUnrestricted smallUnrestricted n).count=_
      rw [iterate_count,oddU_count]
      dsimp [n]
      omega
    rw [←sz,←count]
    exact ⟨close A smallUnrestricted,by rw [close_card,smallU_size]⟩

theorem unrestricted_attains (k : ℕ) : Nonempty (Realization (7+4*k+2*(k%2)) k) := by
  obtain ⟨R,_⟩ := unrestricted_attains_with_ambient k
  exact ⟨R⟩

private noncomputable def smallDraw : RootDraw smallPlanar.graph smallPlanar.port :=
  RootDraw.fromKit CanonicalCubeDrawing.drawn
private noncomputable def oddDraw : RootDraw oddPlanar.graph oddPlanar.port :=
  RootDraw.fromKit FifteenBridge.drawn

private noncomputable def iterateDraw (A B : BranchPack) (asDraw : RootDraw A.graph A.port)
    (bsDraw : RootDraw B.graph B.port) :
    ∀ n : ℕ, RootDraw (iterate A B n).graph (iterate A B n).port
  | 0 => asDraw
  | n+1 => forkDraw (iterateDraw A B asDraw bsDraw n) bsDraw

/-- The planar potential bound is attained for all numbers of internal bridges. -/
theorem planar_attains_with_ambient (k : ℕ) :
    ∃ R : Realization (9+5*k+k%2) k,
      PlanarTheorem.HasIndependentEdgeDrawing R.graph ∧ Fintype.card R.V=(9+5*k+k%2)+9 := by
  let n := k/2
  by_cases h : k%2=0
  · let A := iterate smallPlanar smallPlanar n
    have sz : A.size=9+5*k+k%2 := by
      change (iterate smallPlanar smallPlanar n).size=_
      rw [iterate_size,smallP_size]
      dsimp [n]
      omega
    have count : A.count=k := by
      change (iterate smallPlanar smallPlanar n).count=_
      rw [iterate_count,smallP_count]
      dsimp [n]
      omega
    rw [←sz,←count]
    exact ⟨close A smallPlanar,join_planar (iterateDraw smallPlanar smallPlanar smallDraw smallDraw n) smallDraw,by rw [close_card,smallP_size]⟩
  · let A := iterate oddPlanar smallPlanar n
    have sz : A.size=9+5*k+k%2 := by
      change (iterate oddPlanar smallPlanar n).size=_
      rw [iterate_size,oddP_size,smallP_size]
      dsimp [n]
      omega
    have count : A.count=k := by
      change (iterate oddPlanar smallPlanar n).count=_
      rw [iterate_count,oddP_count]
      dsimp [n]
      omega
    rw [←sz,←count]
    exact ⟨close A smallPlanar,join_planar (iterateDraw oddPlanar smallPlanar oddDraw smallDraw n) smallDraw,by rw [close_card,smallP_size]⟩

theorem planar_attains (k : ℕ) :
    ∃ R : Realization (9+5*k+k%2) k, PlanarTheorem.HasIndependentEdgeDrawing R.graph := by
  obtain ⟨R,draw,_⟩ := planar_attains_with_ambient k
  exact ⟨R,draw⟩

theorem realization_planar_no_more {k : ℕ} (R : Realization (9+5*k+k%2) k)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing R.graph) {E : Finset (Sym2 R.V)}
    (marks : ∀ e∈E,BridgeWeight.Marked R.graph R.region e) : E.card≤k := by
  have h := BridgeWeight.planar_min_vertices R.graph R.cubic R.tri plane R.one marks
  rw [R.order] at h
  omega

theorem realization_unrestricted_no_more {k : ℕ} (R : Realization (7+4*k+2*(k%2)) k)
    {E : Finset (Sym2 R.V)}
    (marks : ∀ e∈E,BridgeWeight.Marked R.graph R.region e) : E.card≤k := by
  have h := BridgeWeight.unrestricted_min_vertices R.graph R.cubic R.tri R.one marks
  rw [R.order] at h
  omega

#print axioms realization_planar_no_more
#print axioms realization_unrestricted_no_more
#print axioms unrestricted_attains
#print axioms planar_attains
end CubicAttachment.BranchAssembly

