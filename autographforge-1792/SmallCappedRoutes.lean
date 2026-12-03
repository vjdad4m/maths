import SmallCappedGraph

namespace SmallCapped
open SimpleGraph Finset
set_option maxHeartbeats 20000000

abbrev R := Fin 3
abbrev C := Fin 12

def retained (S : Finset V) : Finset V := univ \ S
abbrev J (S : Finset V) := G.induce (retained S : Set V)

def rv (S : Finset V) (r : R) (c : C) (h : grid r c∉S) : retained S :=
  ⟨grid r c,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩

def Clear (S : Finset V) (c : C) : Prop := ∀ r : R,grid r c∉S

def removedGrid (S : Finset V) : Finset (R×C) := univ.filter (fun p=>grid p.1 p.2∈S)

theorem removed_cap (S : Finset V) : (removedGrid S).card≤S.card := by
  have sub : (removedGrid S).image (fun p=>grid p.1 p.2)⊆S := by
    intro v e
    obtain ⟨p,h,rfl⟩ := mem_image.mp e
    exact (mem_filter.mp h).2
  rw [←card_image_of_injective _ grid_inj]
  exact card_le_card sub

theorem vertical (S : Finset V) (c : C) (clean : Clear S c) (r s : R) :
    (J S).Reachable (rv S r c (clean r)) (rv S s c (clean s)) := by
  let f : pathGraph 3→g J S :=
    ⟨fun r=>rv S r c (clean r),by
      intro a b e
      rcases pathGraph_adj.mp e with h|h
      · exact climb c a b h
      · exact (climb c b a h).symm⟩
  exact (pathGraph_preconnected 3 r s).map f

private theorem horizontal (S : Finset V) (r : R) {a b : C} (ab : a≤b)
    (keep : ∀ c : C,a≤c → c≤b → grid r c∉S) :
    (J S).Reachable (rv S r a (keep a le_rfl ab)) (rv S r b (keep b ab le_rfl)) := by
  have go (n : ℕ) : ∀ c : C,c.val=n → ∀ ac : a≤c,∀ cb : c≤b,
      (J S).Reachable (rv S r a (keep a le_rfl ab)) (rv S r c (keep c ac cb)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c cn ac cb
      by_cases e : a=c
      · subst c; exact .rfl
      · have cc : a.val<c.val := lt_of_le_of_ne ac (fun h=>e (Fin.ext h))
        let p : C := ⟨c.val-1,by have h := c.isLt; omega⟩
        have cp : p.val<c.val := by dsimp [p]; omega
        have pc : p≤c := cp.le
        have ap : a≤p := by change a.val≤c.val-1; omega
        have pb : p≤b := pc.trans cb
        have pre := ih p.val (cn ▸ cp) p rfl ap pb
        have e' : (J S).Adj (rv S r p (keep p ap pb)) (rv S r c (keep c ac cb)) :=
          slab r p c (by dsimp [p]; omega)
        exact pre.trans e'.reachable
  exact go b.val b rfl ab le_rfl

private theorem some_row_none (D : Finset (R×C)) (few : D.card≤2) :
    ∃ r : R,∀ c : C,(r,c)∉D := by
  let U := D.image Prod.fst
  have cap : U.card≤2 := card_image_le.trans few
  have existsR : ∃ r : R,r∉U := by
    by_contra! e
    rw [eq_univ_of_forall e,card_univ,Fintype.card_fin] at cap
    omega
  obtain ⟨r,hr⟩ := existsR
  exact ⟨r,fun c h=>hr (mem_image.mpr ⟨(r,c),h,rfl⟩)⟩

private theorem ordered_cols (S : Finset V) (few : (removedGrid S).card≤5)
    {a b : C} (ab : a≤b) (ca : Clear S a) (cb : Clear S b) :
    (J S).Reachable (rv S 0 a (ca 0)) (rv S 0 b (cb 0)) := by
  let D := removedGrid S
  let I := D.filter (fun p=>a≤p.2 ∧ p.2≤b)
  let O := D.filter (fun p=>p.2≤a ∨ b≤p.2)
  have disj : Disjoint I O := by
    refine disjoint_left.mpr ?_
    rintro ⟨r,c⟩ i o
    obtain ⟨Dmem,ac,cb'⟩ := mem_filter.mp i
    have hs := (mem_filter.mp Dmem).2
    rcases (mem_filter.mp o).2 with h|h
    · have eq : c=a := le_antisymm h ac
      subst c
      exact ca r hs
    · have eq : c=b := le_antisymm cb' h
      subst c
      exact cb r hs
  have une : I∪O⊆D := union_subset (filter_subset _ _) (filter_subset _ _)
  have total := card_le_card une
  rw [card_union_of_disjoint disj] at total
  have dc : D.card≤5 := few
  by_cases fi : I.card≤2
  · obtain ⟨r,hr⟩ := some_row_none I fi
    have keep (c : C) (ac : a≤c) (cc : c≤b) : grid r c∉S := fun h=>
      hr c (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,ac,cc⟩)
    exact (vertical S a ca 0 r).trans ((horizontal S r ab keep).trans (vertical S b cb r 0))
  · have fo : O.card≤2 := by change D.card≤5 at dc; omega
    obtain ⟨r,hr⟩ := some_row_none O fo
    have keep (c : C) (h : c≤a ∨ b≤c) : grid r c∉S :=
      fun hS=>hr c (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hS⟩,h⟩)
    have zero : (0:C)≤a := Fin.zero_le _
    have last : b≤(11:C) := by change b.val≤11; have h := b.isLt; omega
    have left := horizontal S r zero (fun c _ le=>keep c (Or.inl le))
    have right := horizontal S r last (fun c le _=>keep c (Or.inr le))
    have bridged : (J S).Adj (rv S r 0 (keep 0 (Or.inl zero))) (rv S r 11 (keep 11 (Or.inr last))) :=
      (wrap r).symm
    exact (vertical S a ca 0 r).trans (left.symm.trans (bridged.reachable.trans (right.symm.trans (vertical S b cb r 0))))

theorem columns_conn (S : Finset V) (few : (removedGrid S).card≤5) (a b : C)
    (ca : Clear S a) (cb : Clear S b) :
    (J S).Reachable (rv S 0 a (ca 0)) (rv S 0 b (cb 0)) := by
  rcases le_total a b with e|e
  · exact ordered_cols S few e ca cb
  · exact (ordered_cols S few e cb ca).symm

#print axioms columns_conn
end SmallCapped
