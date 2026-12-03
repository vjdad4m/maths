import TriameterExternalMatching
import CliqueEvenMatching

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

private theorem arm_tip_dist_adjacent {V : Type*} {G : SimpleGraph V} {x y : V} {n k : ℕ}
    (A : PathArm G x n) (B : PathArm G y k) (xy : G.Adj x y) :
    G.dist A.tip B.tip≤n+k+1 := by
  obtain ⟨p,hp⟩ := A.prefix_walk (Fin.last n)
  obtain ⟨q,hq⟩ := B.prefix_walk (Fin.last k)
  have D := G.dist_le (p.reverse.append (.cons xy q))
  simp only [Walk.length_append,Walk.length_reverse,Walk.length_cons,hp,hq,Fin.val_last] at D
  unfold PathArm.tip
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Three distinct ports on a four-clique provide at least three units of
slack in the four-times-matching bound for the sum of tip distances. -/
theorem tips_distance_four_matching_of_clique_ports
    {M : Family V} (m : IsMaximum G M) {S : Finset V}
    (clique : G.IsClique (S:Set V)) (sz : S.card=4)
    {x y z : V} (xs : x∈S) (ys : y∈S) (zs : z∈S)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) {a b c : ℕ}
    (A : PathArm G x a) (B : PathArm G y b) (C : PathArm G z c)
    (ab : Disjoint A.tailSet B.tailSet) (ac : Disjoint A.tailSet C.tailSet)
    (bc : Disjoint B.tailSet C.tailSet)
    (as : ∀ v∈A.tailSet,v∉S) (bs : ∀ v∈B.tailSet,v∉S) (cs : ∀ v∈C.tailSet,v∉S) :
    G.dist A.tip B.tip+G.dist A.tip C.tip+G.dist B.tip C.tip+3≤4*M.card := by
  classical
  let i := decide (a%2=1)
  let j := decide (b%2=1)
  let k := decide (c%2=1)
  obtain ⟨P,p,pm,pc,ps⟩ := pack_arm G A i
  obtain ⟨Q,q,qm,qc,qs⟩ := pack_arm G B j
  obtain ⟨R,r,rm,rc,rs⟩ := pack_arm G C k
  have sep {a b : ℕ} {u v : V} (A : PathArm G u a) (B : PathArm G v b)
      (us : u∈S) (vs : v∈S) (uv : u≠v) {P Q : Family V} {i j : Bool}
      (s : ∀ w∈used P,w∈A.tailSet ∨ (i=true ∧ w=u))
      (t : ∀ w∈used Q,w∈B.tailSet ∨ (j=true ∧ w=v))
      (d : Disjoint A.tailSet B.tailSet) (hA : ∀ w∈A.tailSet,w∉S)
      (hB : ∀ w∈B.tailSet,w∉S) : Disjoint (used P) (used Q) := by
    refine disjoint_left.mpr fun w wp wq => ?_
    rcases s w wp with ha|⟨_,rfl⟩ <;> rcases t _ wq with hb|⟨_,e⟩
    · exact Set.disjoint_left.mp d ha hb
    · exact hA _ ha (e.symm ▸ vs)
    · exact hB _ hb us
    · exact uv e
  have pq := sep A B xs ys xy ps qs ab as bs
  have pr := sep A C xs zs xz ps rs ac as cs
  have qr := sep B C ys zs yz qs rs bc bs cs
  have pqR : Disjoint (used (P ∪ Q)) (used R) := by
    refine disjoint_left.mpr fun v vpq vr=>?_
    obtain ⟨e,he,hv⟩ := mem_used.mp vpq
    rcases mem_union.mp he with ep|eq
    · exact disjoint_left.mp pr (mem_used.mpr ⟨e,ep,hv⟩) vr
    · exact disjoint_left.mp qr (mem_used.mpr ⟨e,eq,hv⟩) vr
  let N := P∪Q∪R
  have pqEdge : P∪Q⊆edges G := union_subset p q
  have ne : N⊆edges G := union_subset pqEdge r
  have nm : Matching N := matching_union_disjoint (matching_union_disjoint pm qm pq) rm pqR
  have nc : N.card=(a+i.toNat)/2+(b+j.toNat)/2+(c+k.toNat)/2 := by
    dsimp [N]
    rw [matching_union_card G pqEdge pqR,matching_union_card G p pq,pc,qc,rc]
  let blocked (w : V) (b : Bool) : Finset V := if b then {w} else ∅
  have blocked_size (w : V) (b : Bool) : (blocked w b).card=b.toNat := by cases b <;> simp [blocked]
  have blocked_mem (w : V) (b : Bool) : w∈blocked w b ↔ b=true := by cases b <;> simp [blocked]
  let H := blocked x i ∪ blocked y j ∪ blocked z k
  have roomBound : (S∩used N).card ≤ i.toNat + j.toNat + k.toNat := by
    have sub : S∩used N⊆H := by
      intro w hw
      obtain ⟨sw,uw⟩ := mem_inter.mp hw
      obtain ⟨e,he,ew⟩ := mem_used.mp uw
      change e∈ P∪Q∪R at he
      rcases mem_union.mp he with hpq|hr
      · rcases mem_union.mp hpq with hp|hq
        · rcases ps w (mem_used.mpr ⟨e,hp,ew⟩) with f|⟨f,rfl⟩
          · exact (as _ f sw).elim
          · exact mem_union_left _ (mem_union_left _ ((blocked_mem _ _).mpr f))
        · rcases qs w (mem_used.mpr ⟨e,hq,ew⟩) with f|⟨f,rfl⟩
          · exact (bs _ f sw).elim
          · exact mem_union_left _ (mem_union_right _ ((blocked_mem _ _).mpr f))
      · rcases rs w (mem_used.mpr ⟨e,hr,ew⟩) with f|⟨f,rfl⟩
        · exact (cs _ f sw).elim
        · exact mem_union_right _ ((blocked_mem _ _).mpr f)
    have cap := (card_le_card sub).trans (card_union_le (blocked x i∪blocked y j) (blocked z k))
    have cap2 := card_union_le (blocked x i) (blocked y j)
    rw [blocked_size] at cap
    rw [blocked_size,blocked_size] at cap2
    omega
  let o := i.toNat+j.toNat+k.toNat
  have hk : 2*((4-o)/2) ≤ (S\used N).card := by
    have p := card_sdiff_add_card_inter S (used N)
    rw [sz] at p
    have h : (S∩used N).card ≤ o := roomBound
    omega
  obtain ⟨T,ts,ht⟩ := exists_subset_card_eq hk
  have sSub : T⊆S := ts.trans (sdiff_subset)
  obtain ⟨K,ke,km,ku,kq⟩ := match_even_clique G _ T ht (clique.subset sSub)
  have sepNK : Disjoint (used N) (used K) := by
    rw [ku]
    exact disjoint_left.mpr fun v n t => (mem_sdiff.mp (ts t)).2 n
  have lb := m.2.2 (N∪K) (union_subset ne ke) (matching_union_disjoint nm km sepNK)
  rw [matching_union_card G ne sepNK,nc,kq] at lb
  have d1 := arm_tip_dist_adjacent A B (clique xs ys xy)
  have d2 := arm_tip_dist_adjacent A C (clique xs zs xz)
  have d3 := arm_tip_dist_adjacent B C (clique ys zs yz)
  dsimp [o,i,j,k] at lb
  by_cases ea : a%2=1 <;> by_cases eb : b%2=1 <;> by_cases ec : c%2=1 <;>
    simp [ea,eb,ec] at lb <;> omega

#print axioms tips_distance_four_matching_of_clique_ports
end MaximumMatchingAugment
