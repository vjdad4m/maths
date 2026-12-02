import Std.Tactic.BVDecide.LRAT.Internal.CompactLRATCheckerSound
import Std.Tactic.BVDecide.LRAT.Internal.Convert
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card

namespace PlanarObstructionData
open Finset
open Std.Sat Std.Tactic.BVDecide.LRAT.Internal
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def intLit (i : Int) : Literal (PosFin 36) :=
  if h : 0<i.natAbs ∧ i.natAbs<36 then (⟨i.natAbs,h⟩,decide (0<i))
  else (⟨1,by decide⟩,false)

abbrev V := Fin 7
def table : Fin 36 → V×V×V := ![(0, 0, 0),(0, 1, 2),(0, 1, 3),(0, 1, 4),(0, 1, 5),(0, 1, 6),(0, 2, 3),(0, 2, 4),(0, 2, 5),(0, 2, 6),(0, 3, 4),(0, 3, 5),(0, 3, 6),(0, 4, 5),(0, 4, 6),(0, 5, 6),(1, 2, 3),(1, 2, 4),(1, 2, 5),(1, 2, 6),(1, 3, 4),(1, 3, 5),(1, 3, 6),(1, 4, 5),(1, 4, 6),(1, 5, 6),(2, 3, 4),(2, 3, 5),(2, 3, 6),(2, 4, 5),(2, 4, 6),(2, 5, 6),(3, 4, 5),(3, 4, 6),(3, 5, 6),(4, 5, 6)]
def code (a b c : V) : Int := (![![![0,0,0,0,0,0,0],![0,0,1,2,3,4,5],![0,-1,0,6,7,8,9],![0,-2,-6,0,10,11,12],![0,-3,-7,-10,0,13,14],![0,-4,-8,-11,-13,0,15],![0,-5,-9,-12,-14,-15,0]],![![0,0,-1,-2,-3,-4,-5],![0,0,0,0,0,0,0],![1,0,0,16,17,18,19],![2,0,-16,0,20,21,22],![3,0,-17,-20,0,23,24],![4,0,-18,-21,-23,0,25],![5,0,-19,-22,-24,-25,0]],![![0,1,0,-6,-7,-8,-9],![-1,0,0,-16,-17,-18,-19],![0,0,0,0,0,0,0],![6,16,0,0,26,27,28],![7,17,0,-26,0,29,30],![8,18,0,-27,-29,0,31],![9,19,0,-28,-30,-31,0]],![![0,2,6,0,-10,-11,-12],![-2,0,16,0,-20,-21,-22],![-6,-16,0,0,-26,-27,-28],![0,0,0,0,0,0,0],![10,20,26,0,0,32,33],![11,21,27,0,-32,0,34],![12,22,28,0,-33,-34,0]],![![0,3,7,10,0,-13,-14],![-3,0,17,20,0,-23,-24],![-7,-17,0,26,0,-29,-30],![-10,-20,-26,0,0,-32,-33],![0,0,0,0,0,0,0],![13,23,29,32,0,0,35],![14,24,30,33,0,-35,0]],![![0,4,8,11,13,0,-15],![-4,0,18,21,23,0,-25],![-8,-18,0,27,29,0,-31],![-11,-21,-27,0,32,0,-34],![-13,-23,-29,-32,0,0,-35],![0,0,0,0,0,0,0],![15,25,31,34,35,0,0]],![![0,5,9,12,14,15,0],![-5,0,19,22,24,25,0],![-9,-19,0,28,30,31,0],![-12,-22,-28,0,33,34,0],![-14,-24,-30,-33,0,35,0],![-15,-25,-31,-34,-35,0,0],![0,0,0,0,0,0,0]]]) a b c

def index (i : PosFin 36) : Fin 36 := ⟨i.val,i.prop.2⟩

def sameCyclic (a b c : V) (t : V×V×V) : Prop :=
  (a,b,c)=t ∨ (a,b,c)=(t.2.1,t.2.2,t.1) ∨ (a,b,c)=(t.2.2,t.1,t.2.1)

theorem code_is_valid : ∀ a b c : V,a≠b → a≠c → b≠c →
    let l := intLit (code a b c)
    if l.2 then sameCyclic a b c (table (index l.1)) else
      sameCyclic a c b (table (index l.1)) := by
  let _ : ∀ a b c : V,DecidablePred (sameCyclic a b c) := fun _ _ _ _=>inferInstanceAs
    (Decidable (_ ∨ _ ∨ _))
  decide

theorem flip_lit : ∀ (i : Int), i≠0 → i.natAbs<36 →
    (intLit (-i)).1=(intLit i).1 ∧ (intLit (-i)).2 = !(intLit i).2 := by
  intro i ne bounds
  have pos : 0<i.natAbs := Int.natAbs_pos.mpr ne
  have h : 0<i.natAbs ∧ i.natAbs<36 := ⟨pos,bounds⟩
  have hn : 0<(-i).natAbs ∧ (-i).natAbs<36 := by simpa only [Int.natAbs_neg] using h
  have f : intLit i=(⟨i.natAbs,h⟩,decide (0<i)) := by unfold intLit; rw [dif_pos h]
  have g : intLit (-i)=(⟨(-i).natAbs,hn⟩,decide (0< -i)) := by unfold intLit; rw [dif_pos hn]
  rw [f,g]
  refine ⟨Subtype.ext (Int.natAbs_neg i),?_⟩
  change decide (0< -i)=!decide (0<i)
  rcases lt_or_gt_of_ne ne with l|l
  · rw [decide_eq_true (by omega : 0< -i),decide_eq_false (by omega : ¬0<i)]
    rfl
  · rw [decide_eq_false (by omega : ¬0< -i),decide_eq_true l]
    rfl

theorem code_in_bounds : ∀ a b c : V,a≠b → a≠c → b≠c →
    code a b c≠0 ∧ (code a b c).natAbs<36 := by decide

inductive Rule where
  | gp (i j k l m : V)
  | aff (a b c d : V)
  | cross (a b c d : V)

def nodes : Rule→List V
  | .gp i j k l m => [i,j,k,l,m]
  | .aff a b c d => [a,b,c,d]
  | .cross a b c d => [a,b,c,d]

def edgeList : Finset (V×V) := {(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6)}

def admissible (r : Rule) : Prop :=
  (nodes r).Nodup ∧ match r with
    | .cross a b c d => (a,b)∈edgeList ∧ (c,d)∈edgeList
    | _ => True

instance (r : Rule) : Decidable (admissible r) := by
  cases r <;> unfold admissible <;> dsimp only <;> infer_instance

def rules : Fin 166→Rule := ![.gp 0 1 2 3 4,
.gp 0 1 2 3 5,
.gp 0 1 2 3 6,
.gp 0 1 2 4 5,
.gp 0 1 2 4 6,
.gp 0 1 2 5 6,
.gp 0 1 3 4 5,
.gp 0 1 3 4 6,
.gp 0 1 3 5 6,
.gp 0 1 4 5 6,
.gp 0 2 3 4 5,
.gp 0 2 3 4 6,
.gp 0 2 3 5 6,
.gp 0 2 4 5 6,
.gp 0 3 4 5 6,
.gp 1 0 2 3 4,
.gp 1 0 2 3 5,
.gp 1 0 2 3 6,
.gp 1 0 2 4 5,
.gp 1 0 2 4 6,
.gp 1 0 2 5 6,
.gp 1 0 3 4 5,
.gp 1 0 3 4 6,
.gp 1 0 3 5 6,
.gp 1 0 4 5 6,
.gp 1 2 3 4 5,
.gp 1 2 3 4 6,
.gp 1 2 3 5 6,
.gp 1 2 4 5 6,
.gp 1 3 4 5 6,
.gp 2 0 1 3 4,
.gp 2 0 1 3 5,
.gp 2 0 1 3 6,
.gp 2 0 1 4 5,
.gp 2 0 1 4 6,
.gp 2 0 1 5 6,
.gp 2 0 3 4 5,
.gp 2 0 3 4 6,
.gp 2 0 3 5 6,
.gp 2 0 4 5 6,
.gp 2 1 3 4 5,
.gp 2 1 3 4 6,
.gp 2 1 3 5 6,
.gp 2 1 4 5 6,
.gp 2 3 4 5 6,
.gp 3 0 1 2 4,
.gp 3 0 1 2 5,
.gp 3 0 1 2 6,
.gp 3 0 1 4 5,
.gp 3 0 1 4 6,
.gp 3 0 1 5 6,
.gp 3 0 2 4 5,
.gp 3 0 2 4 6,
.gp 3 0 2 5 6,
.gp 3 0 4 5 6,
.gp 3 1 2 4 5,
.gp 3 1 2 4 6,
.gp 3 1 2 5 6,
.gp 3 1 4 5 6,
.gp 3 2 4 5 6,
.gp 4 0 1 2 3,
.gp 4 0 1 2 5,
.gp 4 0 1 2 6,
.gp 4 0 1 3 5,
.gp 4 0 1 3 6,
.gp 4 0 1 5 6,
.gp 4 0 2 3 5,
.gp 4 0 2 3 6,
.gp 4 0 2 5 6,
.gp 4 0 3 5 6,
.gp 4 1 2 3 5,
.gp 4 1 2 3 6,
.gp 4 1 2 5 6,
.gp 4 1 3 5 6,
.gp 4 2 3 5 6,
.gp 5 0 1 2 3,
.gp 5 0 1 2 4,
.gp 5 0 1 2 6,
.gp 5 0 1 3 4,
.gp 5 0 1 3 6,
.gp 5 0 1 4 6,
.gp 5 0 2 3 4,
.gp 5 0 2 3 6,
.gp 5 0 2 4 6,
.gp 5 0 3 4 6,
.gp 5 1 2 3 4,
.gp 5 1 2 3 6,
.gp 5 1 2 4 6,
.gp 5 1 3 4 6,
.gp 5 2 3 4 6,
.gp 6 0 1 2 3,
.gp 6 0 1 2 4,
.gp 6 0 1 2 5,
.gp 6 0 1 3 4,
.gp 6 0 1 3 5,
.gp 6 0 1 4 5,
.gp 6 0 2 3 4,
.gp 6 0 2 3 5,
.gp 6 0 2 4 5,
.gp 6 0 3 4 5,
.gp 6 1 2 3 4,
.gp 6 1 2 3 5,
.gp 6 1 2 4 5,
.gp 6 1 3 4 5,
.gp 6 2 3 4 5,
.aff 0 1 2 3,
.aff 0 1 2 4,
.aff 0 1 2 5,
.aff 0 1 2 6,
.aff 0 1 3 4,
.aff 0 1 3 5,
.aff 0 1 3 6,
.aff 0 1 4 5,
.aff 0 1 4 6,
.aff 0 1 5 6,
.aff 0 2 3 4,
.aff 0 2 3 5,
.aff 0 2 3 6,
.aff 0 2 4 5,
.aff 0 2 4 6,
.aff 0 2 5 6,
.aff 0 3 4 5,
.aff 0 3 4 6,
.aff 0 3 5 6,
.aff 0 4 5 6,
.aff 1 2 3 4,
.aff 1 2 3 5,
.aff 1 2 3 6,
.aff 1 2 4 5,
.aff 1 2 4 6,
.aff 1 2 5 6,
.aff 1 3 4 5,
.aff 1 3 4 6,
.aff 1 3 5 6,
.aff 1 4 5 6,
.aff 2 3 4 5,
.aff 2 3 4 6,
.aff 2 3 5 6,
.aff 2 4 5 6,
.aff 3 4 5 6,
.cross 0 4 1 3,
.cross 0 4 1 5,
.cross 0 4 2 3,
.cross 0 4 2 5,
.cross 0 4 3 6,
.cross 0 5 1 3,
.cross 0 5 1 4,
.cross 0 5 2 3,
.cross 0 5 2 4,
.cross 0 5 3 6,
.cross 0 6 1 3,
.cross 0 6 1 4,
.cross 0 6 1 5,
.cross 0 6 2 3,
.cross 0 6 2 4,
.cross 0 6 2 5,
.cross 1 3 2 4,
.cross 1 3 2 5,
.cross 1 4 2 3,
.cross 1 4 2 5,
.cross 1 4 3 6,
.cross 1 5 2 3,
.cross 1 5 2 4,
.cross 1 5 3 6,
.cross 2 4 3 6,
.cross 2 5 3 6]

theorem all_admissible : ∀ i, admissible (rules i) := by decide

def rows : Nat→List (List Bool)
  | 0 => [[]]
  | n+1 => (rows n).map (fun r=>false::r) ++ (rows n).map (fun r=>true::r)

/-- A clause excluding exactly the listed signs on its arguments. -/
def ban (cs : List Int) (bs : List Bool) : List Int :=
  List.zipWith (fun z b => if b then -z else z) cs bs

def coords : Rule→List Int
  | .gp i j k l m =>
    [code i j k,code i l m,code i j l,code i k m,code i j m,code i k l]
  | .aff a b c d => [code a b c,-code a b d,code a c d,-code b c d]
  | .cross a b c d => [code a b c,code a b d,code c d a,code c d b]

def gpForbidden (r : List Bool) : Bool :=
  let a := r[0]! == r[1]!
  let b := r[2]! != r[3]!
  let c := r[4]! == r[5]!
  (a==b) && (a==c)

def forbidden : Rule→List (List Bool)
  | .gp .. => (rows 6).filter gpForbidden
  | .aff .. => [[true,true,true,true],[false,false,false,false]]
  | .cross .. => (rows 2).map (fun r=>[r[0]!,!r[0]!,r[1]!,!r[1]!])

def ruleClauses (r : Rule) : List (List Int) := (forbidden r).map (ban (coords r))

def generated : Array (List Int) :=
  ((List.ofFn rules).flatMap ruleClauses).toArray

def input : Array (List Int) := generated

def inputCnf : CNF (PosFin 36) := ⟨input.map (List.map intLit)⟩

def formula : DefaultFormula 36 :=
  DefaultFormula.ofArray (#[none] ++ CNF.convertLRAT' inputCnf)

theorem diagram_formula : generated=input := rfl

#print axioms diagram_formula
end PlanarObstructionData
