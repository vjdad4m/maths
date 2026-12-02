import SharpCoverTranslation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A local two-edge switch controls perfect matchings in induced-C₄-free graphs. -/
namespace ChordalMatchSwap
open Finset SimpleGraph MatchingTotal SharpCoverTranslation
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exists_pair {A : Finset V} (h : A∈edges G) :
    ∃ a b,G.Adj a b ∧ A={a,b} := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  induction p using Sym2.inductionOn with
  | _ a b => exact ⟨a,b,G.mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩

theorem pair_mem {a b : V} (h : G.Adj a b) : ({a,b}:Finset V)∈edges G :=
  mem_image.mpr ⟨s(a,b),G.mem_edgeFinset.mpr h,Sym2.toFinset_mk_eq⟩

theorem pair_adj {a b : V} (h : ({a,b}:Finset V)∈edges G) : G.Adj a b := by
  obtain ⟨x,y,xy,eq⟩ := exists_pair G h
  have ab : a≠b := by
    intro e
    subst b
    have H := congrArg Finset.card eq
    simp [xy.ne] at H
  have aa : a=x ∨ a=y := by simpa [eq] using (mem_insert_self a ({b}:Finset V))
  have bb : b=x ∨ b=y := by simpa [eq] using
    (mem_insert_of_mem (mem_singleton_self b) : b∈({a,b}:Finset V))
  rcases aa with rfl|rfl <;> rcases bb with h|h
  · exact (ab h.symm).elim
  · exact h.symm ▸ xy
  · exact h.symm ▸ xy.symm
  · exact (ab h.symm).elim

theorem edge_card {e : Finset V} (he : e∈edges G) : e.card=2 := by
  obtain ⟨a,b,h,rfl⟩ := exists_pair G he
  exact card_pair h.ne

def Deficient : Prop := ∃ M : Family V, MaxMatching (edges G) M ∧ 2*M.card<Fintype.card V

structure Perfect (M : Family V) : Prop where
  subset : M⊆edges G
  disjoint : Matching M
  covers : ∀ a : V,∃ e∈M,a∈e

theorem paired_at {M : Family V} (P : Perfect G M) (a : V) :
    ∃ b, G.Adj a b ∧ ({a,b}:Finset V)∈M := by
  obtain ⟨e,he,ha⟩ := P.covers a
  obtain ⟨x,y,adj,rfl⟩ := exists_pair G (P.subset he)
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨y,adj,he⟩
  · exact ⟨x,adj.symm,by simpa [pair_comm] using he⟩

theorem perfect_card {M : Family V} (P : Perfect G M) : Fintype.card V=2*M.card := by
  have eq : M.biUnion id=univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨e,he,h⟩ := P.covers v
    exact mem_biUnion.mpr ⟨e,he,h⟩
  have C := card_biUnion (s:=M) (t:=id) (fun a ha b hb ne=>P.disjoint a ha b hb ne)
  rw [eq,card_univ] at C
  have sums : (∑ e∈M,e.card)=2*M.card := by
    simp [sum_congr rfl fun e h=>edge_card G (P.subset h),Nat.mul_comm]
  exact C.trans sums

/-- Replace two perfect-matching edges by a single crossing edge. Only the
two discarded endpoints are now uncovered. -/
theorem splice {M : Family V} (H : Perfect G M)
    {a b c d : V} (P : ({a,b}:Finset V)∈M) (Q : ({c,d}:Finset V)∈M)
    (pq : ({a,b}:Finset V)≠{c,d}) (ac : G.Adj a c) :
    ∃ T : Family V,T⊆edges G ∧ Matching T ∧ T.card+1=M.card ∧
      ({a,c}:Finset V)∈T ∧
      (∀ v, (∀ e∈T,v∉e) → v=b ∨ v=d) ∧
      (∀ e∈T,b∉e ∧ d∉e) := by
  classical
  let R := (M.erase {a,b}).erase {c,d}
  let T := insert ({a,c}:Finset V) R
  have inR (u : Finset V) : u∈R ↔ u≠{c,d} ∧ u≠{a,b} ∧ u∈M := by simp [R]
  have subR : R⊆M := fun u hu=>((inR u).mp hu).2.2
  have dis (u : Finset V) (hu : u∈R) : Disjoint ({a,c}:Finset V) u := by
    have ⟨nQ,nP,h⟩ := (inR u).mp hu
    have dP := Finset.disjoint_left.mp (H.disjoint _ P _ h (fun e=>nP e.symm))
    have dQ := Finset.disjoint_left.mp (H.disjoint _ Q _ h (fun e=>nQ e.symm))
    rw [Finset.disjoint_left]
    intro x hx xu
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact dP (mem_insert_self _ _) xu
    · exact dQ (mem_insert_self _ _) xu
  have acR : ({a,c}:Finset V)∉R := fun h=>
    Finset.disjoint_left.mp (dis _ h) (mem_insert_self _ _) (mem_insert_self _ _)
  have size : T.card+1=M.card := by
    have jp : ({c,d}:Finset V)∈M.erase {a,b} := mem_erase.mpr ⟨fun e=>pq e.symm,Q⟩
    have h1 := card_erase_add_one P
    have h2 := card_erase_add_one jp
    change R.card+1=(M.erase {a,b}).card at h2
    dsimp [T]
    rw [card_insert_of_notMem acR]
    omega
  have mat : Matching T := by
    intro u hu v hv uv
    rcases mem_insert.mp hu with e|e <;> rcases mem_insert.mp hv with f|f
    · exact (uv (e.trans f.symm)).elim
    · rw [e]; exact dis _ f
    · rw [f]; exact (dis _ e).symm
    · exact H.disjoint _ (subR e) _ (subR f) uv
  have cover_except {v : V} (vn : ∀ e∈T,v∉e) : v=b ∨ v=d := by
    obtain ⟨p,hp,vp⟩ := H.covers v
    by_cases p1 : p={a,b}
    · rw [p1,mem_insert,mem_singleton] at vp
      refine Or.inl (vp.resolve_left ?_)
      exact fun q=>vn _ (mem_insert_self _ _) (q ▸ mem_insert_self _ _)
    by_cases p2 : p={c,d}
    · rw [p2,mem_insert,mem_singleton] at vp
      refine Or.inr (vp.resolve_left ?_)
      exact fun q=>vn _ (mem_insert_self _ _) (q ▸ mem_insert_of_mem (mem_singleton_self _))
    exact False.elim (vn p (mem_insert_of_mem ((inR p).mpr ⟨p2,p1,hp⟩)) vp)
  have free (e : Finset V) (he : e∈T) : b∉e ∧ d∉e := by
    rcases mem_insert.mp he with same|small
    · have cross := Finset.disjoint_left.mp (H.disjoint _ P _ Q pq)
      have ba := (pair_adj G (H.subset P)).ne.symm
      have dc := (pair_adj G (H.subset Q)).ne.symm
      have bc : b≠c := fun E=>cross (mem_insert_of_mem (mem_singleton_self b))
        (E.symm ▸ mem_insert_self _ _)
      have da : d≠a := fun E=>cross (E.symm ▸ mem_insert_self _ _)
        (mem_insert_of_mem (mem_singleton_self d))
      simp [same,ba,bc,da,dc]
    · have ⟨nQ,nP,h⟩ := (inR e).mp small
      have dP := Finset.disjoint_left.mp (H.disjoint _ P _ h (fun u=>nP u.symm))
      have dQ := Finset.disjoint_left.mp (H.disjoint _ Q _ h (fun u=>nQ u.symm))
      exact ⟨dP (mem_insert_of_mem (mem_singleton_self b)),dQ (mem_insert_of_mem (mem_singleton_self d))⟩
  have ts : T⊆edges G := insert_subset (pair_mem G ac) (subR.trans H.subset)
  exact ⟨T,ts,mat,size,mem_insert_self _ _,fun _=>cover_except,free⟩

/-- If the discarded vertices are nonadjacent, the splice is maximal. -/
theorem deficient_of_bad_cross {M : Family V} (H : Perfect G M)
    {a b c d : V} (P : ({a,b}:Finset V)∈M) (Q : ({c,d}:Finset V)∈M)
    (pq : ({a,b}:Finset V)≠{c,d}) (ac : G.Adj a c) (bd : ¬G.Adj b d) :
    Deficient G := by
  classical
  obtain ⟨T,ts,mat,size,_,cov,_⟩ := splice G H P Q pq ac
  have cover_except {v : V} (vn : ∀ e∈T,v∉e) : v=b ∨ v=d := cov v vn
  have hit : Hits T (edges G) := by
    intro e he
    by_contra! no
    obtain ⟨x,y,xy,rfl⟩ := exists_pair G he
    have X := cover_except (v:=x) (fun p hp hx=>Finset.disjoint_left.mp (no _ hp)
      (mem_insert_self _ _) hx)
    have Y := cover_except (v:=y) (fun p hp hy=>Finset.disjoint_left.mp (no _ hp)
      (mem_insert_of_mem (mem_singleton_self _)) hy)
    rcases X with rfl|rfl <;> rcases Y with q|q
    · exact xy.ne q.symm
    · exact bd (q ▸ xy)
    · exact bd (q ▸ xy.symm)
    · exact xy.ne q.symm
  have N := perfect_card G H
  exact ⟨T,⟨ts,mat,hit⟩,by omega⟩

/-- If the discarded vertices are adjacent, splice them back in to obtain a
perfect matching containing the given crossing edge. -/
theorem perfect_of_good_cross {M : Family V} (H : Perfect G M)
    {a b c d : V} (P : ({a,b}:Finset V)∈M) (Q : ({c,d}:Finset V)∈M)
    (pq : ({a,b}:Finset V)≠{c,d}) (ac : G.Adj a c) (bd : G.Adj b d) :
    ∃ T : Family V, Perfect G T ∧ ({a,c}:Finset V)∈T := by
  classical
  obtain ⟨T,ts,mat,_,acT,cov,fr⟩ := splice G H P Q pq ac
  let S := insert ({b,d}:Finset V) T
  have dr (t : Finset V) (h : t∈T) : Disjoint ({b,d}:Finset V) t := by
    rw [Finset.disjoint_left]
    intro x hx ex
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (fr t h).1 ex
    · exact (fr t h).2 ex
  refine ⟨S,⟨insert_subset (pair_mem G bd) ts,?_,?_⟩,mem_insert_of_mem acT⟩
  · intro p hp q hq pq
    rcases mem_insert.mp hp with ep|ep <;> rcases mem_insert.mp hq with eq|eq
    · exact (pq (ep.trans eq.symm)).elim
    · rw [ep]; exact dr _ eq
    · rw [eq]; exact (dr _ ep).symm
    · exact mat p ep q eq pq
  · intro x
    by_contra! h
    have X := cov x (fun p hp=>h p (mem_insert_of_mem hp))
    exact h _ (mem_insert_self _ _) (by simpa only [mem_insert,mem_singleton] using X)

theorem opposite_adj {M : Family V} (H : Perfect G M) (notDef : ¬Deficient G)
    {a b c d : V} (P : ({a,b}:Finset V)∈M) (Q : ({c,d}:Finset V)∈M)
    (pq : ({a,b}:Finset V)≠{c,d}) (ac : G.Adj a c) : G.Adj b d := by
  by_contra n
  exact notDef (deficient_of_bad_cross G H P Q pq ac n)

def NoInducedFour : Prop :=
  ∀ a b c d,G.Adj a b → G.Adj b d → G.Adj d c → G.Adj c a →
    a≠d → b≠c → G.Adj a d ∨ G.Adj b c

theorem no_four_from_chordality (ch : IsEmpty (cycleGraph 4 ↪g G)) :
    NoInducedFour G := by
  intro a b c d ab bd dc ca ad bc
  by_contra! h
  let f : Fin 4→V := ![a,b,d,c]
  have inj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [f] at e ⊢
    all_goals exact False.elim (by
      first | exact ab.ne e | exact ab.ne e.symm | exact bd.ne e | exact bd.ne e.symm |
        exact dc.ne e | exact dc.ne e.symm | exact ca.ne e | exact ca.ne e.symm |
        exact ad e | exact ad e.symm | exact bc e | exact bc e.symm)
  have iff (i j : Fin 4) : G.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact iff_of_true ab (by decide)
      | exact iff_of_true ab.symm (by decide)
      | exact iff_of_true bd (by decide)
      | exact iff_of_true bd.symm (by decide)
      | exact iff_of_true dc (by decide)
      | exact iff_of_true dc.symm (by decide)
      | exact iff_of_true ca (by decide)
      | exact iff_of_true ca.symm (by decide)
      | exact iff_of_false h.1 (by decide)
      | exact iff_of_false (fun e=>h.1 e.symm) (by decide)
      | exact iff_of_false h.2 (by decide)
      | exact iff_of_false (fun e=>h.2 e.symm) (by decide)
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
  exact ch.false ⟨⟨f,inj⟩,fun {i j}=>iff i j⟩

theorem cross_neighbors_mate {M : Family V} (h : Perfect G M) (notDef : ¬Deficient G)
    (nofour : NoInducedFour G)
    {a b c d : V} (P : ({a,b}:Finset V)∈M) (Q : ({c,d}:Finset V)∈M)
    (dif : ({a,b}:Finset V)≠{c,d}) (ac : G.Adj a c) : G.Adj a d := by
  have D := Finset.disjoint_left.mp (h.disjoint _ P _ Q dif)
  have ad : a≠d := fun e=>D (mem_insert_self _ _) (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have bc : b≠c := fun e=>D (mem_insert_of_mem (mem_singleton_self _)) (e ▸ mem_insert_self _ _)
  have ab := pair_adj G (h.subset P)
  have cd := pair_adj G (h.subset Q)
  have bd := opposite_adj G h notDef P Q dif ac
  obtain e|e := nofour _ _ _ _ ab bd cd.symm ac.symm ad bc
  · exact e
  · have P' : ({b,a}:Finset V)∈M := by simpa [pair_comm] using P
    have dif' : ({b,a}:Finset V)≠{c,d} := by simpa [pair_comm] using dif
    exact opposite_adj G h notDef P' Q dif' e

#print axioms deficient_of_bad_cross
#print axioms no_four_from_chordality
end ChordalMatchSwap
