import TriameterTwo
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import BurningLegalization

/-! The burning number in diameter two is exactly two or three. -/
namespace DiameterTwo
open Finset SimpleGraph
open scoped ENat Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem burns_two_iff (conn : G.Connected) :
    BurningUpper.BurnsIn G 2 ↔ ∃ a : V,Fintype.card V≤G.degree a+2 := by
  classical
  let : Nonempty V := conn.nonempty
  constructor
  · rintro ⟨f,cov⟩
    let a := f 0
    let b := f 1
    have sub : (univ : Finset V)⊆insert b (insert a (G.neighborFinset a)) := by
      intro v _
      obtain ⟨i,hi⟩ := cov v
      fin_cases i
      · change G.edist v a≤1 at hi
        rw [←(conn v a).coe_dist_eq_edist] at hi
        have d : G.dist v a≤1 := by exact_mod_cast hi
        by_cases z : G.dist v a=0
        · rw [conn.dist_eq_zero_iff.mp z]
          exact mem_insert_of_mem (mem_insert_self _ _)
        · have e : G.dist v a=1 := by omega
          exact mem_insert_of_mem (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
            (G.dist_eq_one_iff_adj.mp e).symm))
      · change G.edist v b≤0 at hi
        have vv : v=b := G.edist_eq_zero_iff.mp (le_antisymm hi bot_le)
        exact mem_insert.mpr (Or.inl vv)
    have C := card_le_card sub
    rw [card_univ] at C
    have A := card_insert_le b (insert a (G.neighborFinset a))
    have B := card_insert_le a (G.neighborFinset a)
    rw [card_neighborFinset_eq_degree] at B
    exact ⟨a,by omega⟩
  · rintro ⟨a,adeg⟩
    let N := insert a (G.neighborFinset a)
    let W := (univ : Finset V)\N
    have E := card_sdiff_add_card_eq_card (subset_univ N)
    rw [card_univ] at E
    have missing : a∉G.neighborFinset a := by simp
    have nc : N.card=G.degree a+1 := by
      dsimp only [N]
      rw [card_insert_of_notMem missing,card_neighborFinset_eq_degree]
    have w : W.card≤1 := by change W.card+N.card=_ at E; omega
    obtain ⟨b,hb⟩ := (card_le_one_iff_subset_singleton (s:=W)).mp w
    let f : Fin 2→V := ![a,b]
    refine ⟨f,fun v=>?_⟩
    by_cases vN : v∈N
    · refine ⟨0,?_⟩
      change G.edist v a≤1
      rcases mem_insert.mp vN with va|adj
      · simp [va]
      · exact (G.edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp adj).symm).le
    · have eq := mem_singleton.mp (hb (mem_sdiff.mpr ⟨mem_univ _,vN⟩))
      refine ⟨1,?_⟩
      change G.edist v b≤0
      simp [eq]

private theorem at_least_two [Nontrivial V] {b : ℕ} (h : BurningUpper.BurnsIn G b) : 2≤b := by
  obtain ⟨f,F⟩ := h
  by_contra! big
  have B : b=0∨b=1 := by omega
  rcases B with rfl|rfl
  · obtain ⟨a,b,_⟩ := ‹Nontrivial V›.exists_pair_ne
    obtain ⟨i,_⟩ := F a
    exact Fin.elim0 i
  · obtain ⟨a,an⟩ := exists_ne (f 0)
    obtain ⟨i,L⟩ := F a
    have eq : i=0 := Subsingleton.elim _ _
    subst i
    change G.edist a (f 0)≤0 at L
    exact an (G.edist_eq_zero_iff.mp (le_antisymm L bot_le))

theorem burning_exact [Nontrivial V] (conn : G.Connected) (sm : Small G) :
    BurningUpper.burning G=(if ∃ a,Fintype.card V≤G.degree a+2 then 2 else 3) := by
  classical
  obtain ⟨a⟩ := conn.nonempty
  have cover : BurningUpper.BurnsIn G 3 := BurningUpper.burn_from_center (H:=G) (r:=2)
    ⟨a,fun v=>by rw [←(conn v a).coe_dist_eq_edist]; exact_mod_cast sm v a⟩
  have W : BurningUpper.BurnsIn G (BurningUpper.burning G) :=
    Nat.sInf_mem (s:={n | BurningUpper.BurnsIn G n}) ⟨_,cover⟩
  have high : BurningUpper.burning G≤3 := Nat.sInf_le (s:={n | BurningUpper.BurnsIn G n}) cover
  have low := at_least_two G W
  by_cases H : ∃ a,Fintype.card V≤G.degree a+2
  · rw [if_pos H]
    have up : BurningUpper.burning G≤2 := Nat.sInf_le
      (s:={n | BurningUpper.BurnsIn G n}) ((burns_two_iff G conn).mpr H)
    omega
  · rw [if_neg H]
    have ne : BurningUpper.burning G≠2 := by
      intro e
      rw [e] at W
      exact H ((burns_two_iff G conn).mp W)
    omega

theorem legal_burning_exact [Nontrivial V] (conn : G.Connected) (sm : Small G) :
    BurningForts.legalBurning G=(if ∃ a,Fintype.card V≤G.degree a+2 then 2 else 3) := by
  obtain ⟨a⟩ := conn.nonempty
  have cover : BurningUpper.BurnsIn G 3 := BurningUpper.burn_from_center (H:=G) (r:=2)
    ⟨a,fun v=>by rw [←(conn v a).coe_dist_eq_edist]; exact_mod_cast sm v a⟩
  rw [BurningForts.equal_burning G conn ⟨_,cover⟩,burning_exact G conn sm]

theorem two_times_burning [Nontrivial V] (conn : G.Connected) (sm : Small G)
    {d : ℕ} (regular : ∀ a,G.degree a=d) :
    CographDistances.triameter G≤2*BurningForts.legalBurning G := by
  classical
  rw [legal_burning_exact G conn sm]
  by_cases H : ∃ a,Fintype.card V≤G.degree a+2
  · obtain ⟨a,w⟩ := H
    rw [if_pos ⟨a,w⟩]
    exact dense_le_four G conn sm (fun x=>by rw [regular x,←regular a]; exact w)
  · rw [if_neg H]
    exact tri_le_six G sm

theorem normalized_1134 [Nontrivial V] (conn : G.Connected) (cograph : CographDistances.Cograph G)
    {d : ℕ} (regular : ∀ a,G.degree a=d) :
    CographDistances.triameter G≤2*BurningForts.legalBurning G :=
  two_times_burning G conn (CographDistances.finite_dist_le_two cograph) regular

#print axioms legal_burning_exact
#print axioms normalized_1134
end DiameterTwo
