#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "${MATHLIB_DIR:?Set MATHLIB_DIR to a built Mathlib checkout}"
[[ $(git rev-parse HEAD) == c44e0c8ee63ca166450922a373c7409c5d26b00b ]]
[[ $(lean --version) == *"version 4.19.0,"* ]]
obj=$(mktemp -d)
trap 'rm -rf -- "$obj"' EXIT
search="$obj:$PWD/.lake/build/lib/lean"
for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do search="$search:$dep"; done
export LEAN_PATH="$search"
{
  for f in Boundary ThirdDegree FourthDegree FifthDegree FifthProduct FifthSwap FifthCommonRoot FifthCredit FifthAggregate FifthZeros SymmetricWeights FifthEnvelopes FifthSubprofile FifthDeficit FifthEligible FifthCompatible FifthGroup FifthGroupUniform FifthSmallGroup FifthSmallWindow FifthUniformEight CycleObstruction Lattice; do
    lean -j1 -DElab.async=false --root="$src" -DwarningAsError=true -o "$obj/$f.olean" "$src/$f.lean"
  done
} | tee "$obj/axioms.log"
for thm in weighted_coefficients weighted_coefficients_third phan_third weighted_fourth phan_fourth fifth_mass_of_singletons fifth_of_symmetric_cores phan_fifth_of_symmetric_complements fifth_of_large_core fifth_of_asymmetric_max_core c6_intersection_closed c6_no_common_coordinate lattice_core_injection lattice_pointwise phan_lattice asymmetric_five_counts asymmetric_no_prerequisite_counts asymmetric_five_weighted fifth_of_some_asymmetric_pair_mass fifth_of_asymmetric_pair_mass fifth_of_pair_mass fifth_uniform_windows phan_fifth_uniform product_three_four_domination weighted_five_swap_mass phan_fifth_weight_swap phan_fifth_many_roots phan_fifth_common_root product_three_four_credit phan_fifth_weight_credit product_three_four_aggregate phan_fifth_aggregate_credit one_quarter_suffices aggregate_ratio_iff supported_three_four_count product_three_four_zero_credit product_three_four_zero_domination phan_fifth_zero_domination phan_fifth_positive_envelope one_quarter_envelope thirteen_and_four_elevenths twelve_and_two_fifteenths phan_fifth_positive_subprofile asymmetric_five_count_bounds fifth_of_asymmetric_handler asymmetric_five_worst asymmetric_five_weighted_refined phan_fifth_refined_deficit phan_fifth_refined_core_budget heavy_windows_card uniform_eligible_budget phan_fifth_uniform_eligible phan_fifth_uniform_eligible_small heavy_windows_compatible_image compatible_budget_implies_refined phan_fifth_compatible_budget uniform_compatible_budget phan_fifth_uniform_triangle_free dependent_layer_bounds dependent_group_window_nonnegative dependent_group_weighted phan_fifth_group_budget uniform_dependent_group_budget phan_fifth_uniform_group anchored_triples_le outsider_triples_le outsider_triples_budget asymmetric_dense_active asymmetric_singleton_gain forced_windows_card root_free_uniform_gain small_group_window_balance fifth_uniform_windows_eight phan_fifth_uniform_eight; do
  grep -Fxq "'UnionClosedBoundary.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$obj/axioms.log"
done
grep -Fxq "'UnionClosedBoundary.fifth_small_group_numeric' depends on axioms: [propext]" "$obj/axioms.log"
