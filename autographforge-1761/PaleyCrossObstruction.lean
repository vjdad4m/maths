import PaleySeventeen

namespace PaleySeventeen
open SimpleGraph Finset

theorem no_three_pairs (a b c d e f : V)
    (ab : a≠b) (cd : c≠d) (ef : e≠f)
    (ac : anti a c) (ad : anti a d) (ae : anti a e) (af : anti a f)
    (bc : anti b c) (bd : anti b d) (be : anti b e) (bf : anti b f)
    (ce : anti c e) (cf : anti c f) (de : anti d e) (df : anti d f) : False := by
  let Q := sharedAnti a b
  let R := Q.filter (fun x=>2≤(Q.filter (anti x)).card)
  have cq : c∈Q := mem_filter.mpr ⟨mem_univ _,ac,bc⟩
  have dq : d∈Q := mem_filter.mpr ⟨mem_univ _,ad,bd⟩
  have eq : e∈Q := mem_filter.mpr ⟨mem_univ _,ae,be⟩
  have fq : f∈Q := mem_filter.mpr ⟨mem_univ _,af,bf⟩
  have good (x y z : V) (hx : x∈Q) (hy : y∈Q) (hz : z∈Q)
      (ne : y≠z) (xy : anti x y) (xz : anti x z) : x∈R := by
    refine mem_filter.mpr ⟨hx,?_⟩
    exact one_lt_card_iff.mpr ⟨y,z,mem_filter.mpr ⟨hy,xy⟩,mem_filter.mpr ⟨hz,xz⟩,ne⟩
  have cc := good c e f cq eq fq ef ce cf
  have dd := good d e f dq eq fq ef de df
  have ee := good e c d eq cq dq cd (anti_flip ce) (anti_flip de)
  have ff := good f c d fq cq dq cd (anti_flip cf) (anti_flip df)
  have sz := three_lt_card_iff.mpr ⟨c,d,e,f,cc,dd,ee,ff,cd,ce.1,cf.1,de.1,df.1,ef⟩
  have cap : R.card≤2 := antipode_degree_cap a b ab
  omega

#print axioms no_three_pairs
end PaleySeventeen
