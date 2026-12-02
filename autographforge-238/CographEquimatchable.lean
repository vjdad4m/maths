import MatchingTotal

/-! No augmented matching is needed in a triangle-free cograph: every
maximal matching has the maximum possible size. -/
namespace CographEquimatchable
open Finset SimpleGraph MatchingTotal
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def TriangleFree : Prop := ∀ a b c, G.Adj a b → G.Adj a c → ¬G.Adj b c
def Bipartite : Prop := ∃ color : V → Bool, ∀ {u v}, G.Adj u v → color u ≠ color v
def Cograph : Prop := ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d →
    ¬G.Adj a c → ¬G.Adj b d → G.Adj a d

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem nbr_twins {u v z : V}
    (ht : TriangleFree G) (hp : Cograph G)
    (hu : G.Adj u z) (hv : G.Adj v z) (hn : ¬G.Adj u v) :
    ∀ x, G.Adj u x ↔ G.Adj v x := by
  have H {u v z x : V} (hu : G.Adj u z) (hv : G.Adj v z) (hn : ¬G.Adj u v) (hx : G.Adj u x) :
      G.Adj v x := by
    by_cases h : x=z
    · exact h ▸ hv
    by_contra hvx
    have hz : ¬G.Adj z x := ht u z x hu hx
    exact hvx (hp v z u x hv hu.symm hx (fun h => hn h.symm) hz)
  exact fun _ => ⟨H hu hv hn,H hv hu (fun h=>hn h.symm)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem reach_partition (ht : TriangleFree G)
    (hp : Cograph G) {r x : V} (H : G.Reachable r x) :
    G.Adj r x ∨ (∀ w, G.Adj r w ↔ G.Adj x w) := by
  obtain ⟨p⟩ := H
  have step {u v : V} (p : G.Walk u v)
      (hx : G.Adj r u ∨ (∀ w,G.Adj r w ↔ G.Adj u w)) :
      G.Adj r v ∨ (∀ w,G.Adj r w ↔ G.Adj v w) := by
    induction p with
    | nil => exact hx
    | @cons u w v e p ih =>
      apply ih
      rcases hx with ad|he
      · have nw : ¬G.Adj r w := ht u r w ad.symm e
        exact Or.inr (nbr_twins G ht hp ad e.symm nw)
      · exact Or.inl ((he w).mpr e)
  exact step p (Or.inr fun _ => Iff.rfl)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem sides_of_edge (ht : TriangleFree G) (hp : Cograph G)
    {r x y : V} (rx : G.Reachable r x) (ex : G.Adj x y) :
    (¬G.Adj r x ∧ G.Adj r y) ∨ (G.Adj r x ∧ ¬G.Adj r y) := by
  rcases reach_partition G ht hp rx with e|h
  · exact Or.inr ⟨e,ht x r y e.symm ex⟩
  · exact Or.inl ⟨fun h₀ => ((h x).mp h₀).ne rfl,(h y).mpr ex⟩

private theorem edge_iff' (e : Finset V) : e∈MatchingTotal.edges G ↔
    ∃ x y, G.Adj x y ∧ e={x,y} := by
  constructor
  · intro hm
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    induction q using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,G.mem_edgeFinset.mp hq,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,h,rfl⟩
    exact mem_image.mpr ⟨s(x,y),G.mem_edgeFinset.mpr h,Sym2.toFinset_mk_eq⟩

/-- A maximum-matching certificate for any maximal matching in a
triangle-free cograph: one saturated side of each component is a vertex cover. -/
theorem every_maximal_is_maximum (ht : TriangleFree G) (hp : Cograph G)
    {M N : Family V} (hm : MaxMatching (edges G) M)
    (hn : N⊆edges G) (hmN : Matching N) : N.card≤M.card := by
  classical
  let D := M.biUnion id
  choose r hr using fun c : G.ConnectedComponent =>
    (show ∃ r : V, G.connectedComponentMk r=c from Quot.exists_rep c)
  let L (c : G.ConnectedComponent) (v : V) := ¬G.Adj (r c) v
  let A (c : G.ConnectedComponent) := ∀ v, G.connectedComponentMk v=c → L c v → v∈D
  let S := (univ : Finset V).filter fun v =>
    let c := G.connectedComponentMk v
    if A c then L c v else ¬L c v
  have coverM {x y : V} (ad : G.Adj x y) : x∈D ∨ y∈D := by
    have hx : ({x,y}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨x,y,ad,rfl⟩
    obtain ⟨e,he,hn⟩ := hm.2.2 _ hx
    obtain ⟨v,hv,hm⟩ := not_disjoint_iff.mp hn
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact Or.inl (mem_biUnion.mpr ⟨e,he,hm⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨e,he,hm⟩)
  have both {x y : V} (ad : G.Adj x y) :
      (x∈S ∧ y∉S) ∨ (y∈S ∧ x∉S) := by
    let c := G.connectedComponentMk x
    have cy : G.connectedComponentMk y=c :=
      ConnectedComponent.connectedComponentMk_eq_of_adj ad.symm
    have hre : G.Reachable (r c) x := ConnectedComponent.exact (hr c)
    have sides := sides_of_edge G ht hp hre ad
    change (¬G.Adj (r c) x ∧ G.Adj (r c) y) ∨ (G.Adj (r c) x ∧ ¬G.Adj (r c) y) at sides
    have sx : x∈S ↔ if A c then ¬G.Adj (r c) x else G.Adj (r c) x := by
      change x∈(univ.filter _) ↔ _
      simp [c,L]
    have sy : y∈S ↔ if A c then ¬G.Adj (r c) y else G.Adj (r c) y := by
      simp [S,cy,L]
    rw [sx,sy]
    rcases sides with ⟨hx,hy⟩|⟨hx,hy⟩ <;> by_cases he : A c <;> simp [hx,hy,he]
  have sub : S⊆D := by
    intro v hv
    let c := G.connectedComponentMk v
    have hv' : if A c then L c v else ¬L c v := (mem_filter.mp hv).2
    by_cases k : A c
    · exact k v rfl (by simpa [k] using hv')
    · have ad : G.Adj (r c) v := by simpa [k,L] using hv'
      have hex : ∃ u, G.connectedComponentMk u=c ∧ L c u ∧ u∉D := by
        by_contra nf
        apply k
        intro u hu hl
        by_contra hn
        exact nf ⟨u,hu,hl,hn⟩
      obtain ⟨u,hc,ul,un⟩ := hex
      have reach : G.Reachable (r c) u := ConnectedComponent.exact ((hr c).trans hc.symm)
      have same := (reach_partition G ht hp reach).resolve_left ul
      exact (coverM ((same v).mp ad)).resolve_left un
  have select (e : N) : ∃ v∈S, v∈e.val := by
    obtain ⟨x,y,ad,eq⟩ := (edge_iff' G _).mp (hn e.2)
    rcases both ad with ⟨he,_⟩|⟨he,_⟩
    · exact ⟨x,he,eq.symm ▸ mem_insert_self ..⟩
    · exact ⟨y,he,eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  choose f mf hf using select
  let ff (e : N) : S := ⟨f e,mf e⟩
  have ff_inj : Function.Injective ff := by
    intro a b q
    by_contra n
    have dis := hmN _ a.2 _ b.2 (fun h => n (Subtype.ext h))
    have h : f a=f b := congrArg Subtype.val q
    exact Finset.disjoint_left.mp dis (hf a) (h.symm ▸ hf b)
  have chooseM (v : S) : ∃ e∈M, v.val∈e := by simpa [D] using (mem_biUnion.mp (sub v.2))
  choose g mg hg using chooseM
  let gg (v : S) : M := ⟨g v,mg v⟩
  have gg_inj : Function.Injective gg := by
    intro u v eq
    have h : g u=g v := congrArg Subtype.val eq
    obtain ⟨x,y,ad,es⟩ := (edge_iff' G _).mp (hm.1 (mg u))
    have um : u.val∈({x,y}:Finset V) := es ▸ hg u
    have vm : v.val∈({x,y}:Finset V) := es ▸ (h.symm ▸ hg v)
    simp only [mem_insert,mem_singleton] at um vm
    rcases both ad with ⟨_,ny⟩|⟨_,nx⟩
    · have ueq := um.resolve_right (fun he => ny (he ▸ u.2))
      have veq := vm.resolve_right (fun he => ny (he ▸ v.2))
      exact Subtype.ext (ueq.trans veq.symm)
    · have ueq := um.resolve_left (fun he => nx (he ▸ u.2))
      have veq := vm.resolve_left (fun he => nx (he ▸ v.2))
      exact Subtype.ext (ueq.trans veq.symm)
  exact (by simpa using Fintype.card_le_of_injective ff ff_inj : N.card≤S.card).trans
    (by simpa using Fintype.card_le_of_injective gg gg_inj : S.card≤M.card)

private theorem some_maximal : ∃ M : Family V, MaxMatching (edges G) M := by
  classical
  let L := (edges G).powerset.filter Matching
  have he : (∅ : Family V)∈L := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Matching]⟩
  obtain ⟨M,hm,hmax⟩ := exists_max_image L Finset.card ⟨∅,he⟩
  obtain ⟨hsub,hmatch⟩ := mem_filter.mp hm
  have hsub := mem_powerset.mp hsub
  refine ⟨M,hsub,hmatch,?_⟩
  intro e he
  by_contra hn
  push Not at hn
  have e_not : e∉M := by
    intro hm
    obtain ⟨u,v,ad,rfl⟩ := (edge_iff' G e).mp he
    have e_mem : u∈({u,v}:Finset V) := mem_insert_self ..
    exact Finset.disjoint_left.mp (hn _ hm) e_mem e_mem
  have hnew : insert e M∈L := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset he hsub),?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with h|h <;> rcases mem_insert.mp hb with q|q
    · exact (ne (h.trans q.symm)).elim
    · subst a
      exact hn b q
    · subst b
      exact (hn a h).symm
    · exact hmatch a h b q ne
  have h := hmax (insert e M) hnew
  rw [card_insert_of_notMem e_not] at h
  omega

theorem normalized_238 (hb : Bipartite G) (hp : Cograph G) :
    maxMatch G≤minMaxMatch G := by
  classical
  have ht : TriangleFree G := by
    obtain ⟨c,hc⟩ := hb
    intro a b d hab had hbd
    have x := hc hab
    have y := hc hbd
    have z := hc had
    cases ea : c a <;> cases eb : c b <;> cases ed : c d <;> simp_all
  let Q := {n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n}
  obtain ⟨M,hm⟩ := some_maximal G
  have A : M.card∈Q := ⟨M,hm,rfl⟩
  obtain ⟨M,hm,hl⟩ := Nat.sInf_mem (s:=Q) ⟨_,A⟩
  change M.card=minMaxMatch G at hl
  rw [← hl]
  unfold maxMatch
  apply Finset.sup_le
  intro N hN
  obtain ⟨he,hM⟩ := mem_filter.mp hN
  exact every_maximal_is_maximum G ht hp hm (mem_powerset.mp he) hM

#print axioms every_maximal_is_maximum
#print axioms normalized_238
end CographEquimatchable
