import BranchAssembly
import MarkedInternalBridges

/-! A cut witness is preserved by grafting at a single port. -/
namespace CubicAttachment.BranchAssembly
open Finset SimpleGraph BridgeWeight
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

def EdgeCut {T : Type*} (G : SimpleGraph T) (e : Sym2 T) : Prop :=
  ∃ x y : T,s(x,y)=e ∧ G.Adj x y ∧
    ∃ c : T→Bool, c x≠c y ∧ ∀ a b,G.Adj a b→c a≠c b→s(a,b)=e

theorem cut_isBridge {T : Type*} {G : SimpleGraph T} {u v : T} (c : T→Bool)
    (diff : c u≠c v) (edge : ∀ a b,G.Adj a b→c a≠c b→s(a,b)=s(u,v)) :
    G.IsBridge s(u,v) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have preserve {a b : T} (p : (G.deleteEdges {s(u,v)}).Walk a b) : c a=c b := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      have data := deleteEdges_adj.mp h
      have e := not_not.mp (fun ne=>data.2 (Set.mem_singleton_iff.mpr (edge _ _ data.1 ne)))
      exact e.trans ih
  exact diff (preserve w)

variable {U V : Type*}
variable (G : SimpleGraph U) (H : SimpleGraph V) (p : U) (q : V)
abbrev ForkV (U V : Type*) := Option (U⊕V)

def leftV : U ↪ ForkV U V :=
  ⟨some ∘ Sum.inl,fun _ _ h=>Sum.inl.inj (Option.some.inj h)⟩
def rightV : V ↪ ForkV U V :=
  ⟨some ∘ Sum.inr,fun _ _ h=>Sum.inr.inj (Option.some.inj h)⟩
def leftE : Sym2 U ↪ Sym2 (ForkV U V) :=
  ⟨Sym2.map leftV,Sym2.map.injective leftV.injective⟩

omit G H p q in
private def leftColor (c : U→Bool) (p : U) : ForkV U V → Bool
  | .some (.inl u) => c u
  | _ => c p

theorem preserve_left_cut {e : Sym2 U} (m : EdgeCut G e) :
    EdgeCut (fork G H p q) (leftE (V:=V) e) := by
  obtain ⟨x,y,rfl,ad,c,d,cross⟩ := m
  refine ⟨leftV x,leftV y,rfl,ad,leftColor c p,d,?_⟩
  rintro (_|(a|a)) (_|(b|b)) ab ne
  all_goals simp [fork,forkAdj,leftColor] at ab ne
  all_goals first | exact congrArg (Sym2.map leftV) (cross _ _ ab ne) | subst_vars; contradiction

private def sideL : ForkV U V→Bool
  | .some (.inl _) => true
  | _ => false
private def sideR : ForkV U V→Bool
  | .some (.inr _) => true
  | _ => false

theorem left_connector_cut : EdgeCut (fork G H p q) s(none,leftV p) := by
  refine ⟨none,leftV p,rfl,rfl,sideL,by change false≠true; decide,?_⟩
  rintro (_|(a|a)) (_|(b|b)) ab ne
  all_goals simp [fork,forkAdj,sideL] at ab ne
  · subst b; rfl
  · subst a; exact Sym2.eq_swap

theorem right_connector_cut : EdgeCut (fork G H p q) s(none,rightV q) := by
  refine ⟨none,rightV q,rfl,rfl,sideR,by change false≠true; decide,?_⟩
  rintro (_|(a|a)) (_|(b|b)) ab ne
  all_goals simp [fork,forkAdj,sideR] at ab ne
  · subst b; rfl
  · subst a; exact Sym2.eq_swap

variable [DecidableEq U] [DecidableEq V]

theorem extend_cut_family {E : Finset (Sym2 U)} (marks : ∀ e∈E,EdgeCut G e) :
    ∃ J : Finset (Sym2 (ForkV U V)), J.card=E.card+2 ∧
      ∀ e∈J,EdgeCut (fork G H p q) e := by
  let EL := E.map (leftE (V:=V))
  let u : Sym2 (ForkV U V) := s(none,leftV p)
  let v : Sym2 (ForkV U V) := s(none,rightV q)
  have none_out (e : Sym2 (ForkV U V)) (n : none∈e) : e∉EL := by
    intro em
    obtain ⟨j,_,rfl⟩ := mem_map.mp em
    obtain ⟨w,_,wh⟩ := Sym2.mem_map.mp n
    exact Option.some_ne_none _ wh
  have ou : u∉EL := none_out u (Sym2.mem_mk_left _ _)
  have ov : v∉EL := none_out v (Sym2.mem_mk_left _ _)
  have ne : v≠u := by
    intro e
    change s(none,rightV q)=s(none,leftV p) at e
    rcases (Sym2.mk_eq_mk_iff
      (p:=((none : ForkV U V),rightV q)) (q:=((none : ForkV U V),leftV p))).mp e with h|h
    · have z := congrArg Prod.snd h
      change some (Sum.inr q)=some (Sum.inl p) at z
      cases z
    · have z := congrArg Prod.fst h
      change none=some (Sum.inl p) at z
      cases z
  refine ⟨insert v (insert u EL),?_,?_⟩
  · have h : v∉insert u EL := fun e=>(mem_insert.mp e).elim ne ov
    rw [card_insert_of_notMem h,card_insert_of_notMem ou]
    simp [EL,Nat.add_assoc]
  · intro e em
    rcases mem_insert.mp em with rfl|em
    · exact right_connector_cut G H p q
    · rcases mem_insert.mp em with rfl|em
      · exact left_connector_cut G H p q
      · obtain ⟨a,ae,rfl⟩ := mem_map.mp em
        exact preserve_left_cut G H p q (marks a ae)

#print axioms cut_isBridge
#print axioms extend_cut_family
end CubicAttachment.BranchAssembly
