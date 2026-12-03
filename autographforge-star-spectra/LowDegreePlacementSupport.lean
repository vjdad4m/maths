import LowDegreePlacement
import ParabolaTranslation

open SimpleGraph Finset
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem low_degree_supports (cap : ∀ a,G.degree a≤2) {a b : V} (ed : G.Adj a b) :
    PositiveBandSupport (lowDegreeX G cap) (lowDegreeBand G) a b ∨
      NegativeBandSupport (lowDegreeX G cap) (lowDegreeBand G) a b := by
  let C := G.connectedComponentMk a
  let M := componentOrder G cap C
  have ba : G.connectedComponentMk b=C := (ConnectedComponent.connectedComponentMk_eq_of_adj ed).symm
  have ha : a∈C.supp := rfl
  have hb : b∈C.supp := (C.mem_supp_iff b).mpr ba
  let i := M.order.symm ⟨a,ha⟩
  let j := M.order.symm ⟨b,hb⟩
  have cg : C.toSimpleGraph.Adj (M.order i) (M.order j) := by
    change C.toSimpleGraph.Adj (M.order (M.order.symm ⟨a,ha⟩)) (M.order (M.order.symm ⟨b,hb⟩))
    rw [M.order.apply_symm_apply,M.order.apply_symm_apply]
    exact ed
  have good := cyclic_para_support (M.edges i j cg)
  let shift := lowDegreeBand G a*(Fintype.card V+1)
  have read (v : V) (hv : v∈C.supp) :
      lowDegreeX G cap v=shift+(M.order.symm ⟨v,hv⟩).val := by
    have eq := congrArg (componentBand G) ((C.mem_supp_iff v).mp hv)
    change lowDegreeBand G v=lowDegreeBand G a at eq
    unfold lowDegreeX
    rw [eq,localComponentIndex_read G cap C v hv]
  have liftVertex (v : V) (band : lowDegreeBand G v=lowDegreeBand G a) : v∈C.supp :=
    (C.mem_supp_iff v).mpr (componentBand_injective G band)
  have lifted (v : V) (hv : v∈C.supp) :
      lineDet (paraPoint (lowDegreeX G cap a)) (paraPoint (lowDegreeX G cap b))
        (paraPoint (lowDegreeX G cap v)) =
      lineDet (paraPoint i.val) (paraPoint j.val) (paraPoint (M.order.symm ⟨v,hv⟩).val) := by
    rw [read a ha,read b hb,read v hv,parabolic_det_translate]
  have neA (v : V) (hv : v∈C.supp) (h : v≠a) : M.order.symm ⟨v,hv⟩≠i :=
    fun e=>h (congrArg Subtype.val (M.order.symm.injective e))
  have neB (v : V) (hv : v∈C.supp) (h : v≠b) : M.order.symm ⟨v,hv⟩≠j :=
    fun e=>h (congrArg Subtype.val (M.order.symm.injective e))
  rcases good with pos|neg
  · left
    intro v band
    dsimp only
    let hv := liftVertex v band
    rw [lifted v hv]
    exact ⟨(pos _).1,fun p q=>(pos _).2 (neA v hv p) (neB v hv q)⟩
  · right
    intro v band
    dsimp only
    let hv := liftVertex v band
    rw [lifted v hv]
    exact ⟨(neg _).1,fun p q=>(neg _).2 (neA v hv p) (neB v hv q)⟩

#print axioms low_degree_supports
end LapComplement
