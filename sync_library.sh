#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# sync_library.sh -- Generate Drake's Owl Library of Liberty from 136 verified .omp capsules
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$ROOT/docs"

CAPSULES="
$ROOT/paper/inaugural.omp
$ROOT/paper/vpvnp_audit.omp
$ROOT/paper/silicon_collider.omp
$ROOT/paper/pnp_witt_frontier.omp
$ROOT/paper/pnp_quadrillion_cumulant.omp
$ROOT/paper/omega_principia.omp
$ROOT/paper/continuation_collider.omp
$ROOT/paper/zero_c_edge_tls13.omp
$ROOT/paper/driverless_smmu_vfio_gb10.omp
$ROOT/paper/non_english_om2_droids.omp
$ROOT/paper/wave_particle_loop.omp
$ROOT/paper/bell_compression_collider.omp
$ROOT/paper/clockfree_layers.omp
$ROOT/paper/omega_trace_debugger.omp
$ROOT/paper/oz_mrmoe.omp
$ROOT/paper/omega_trace.omp
$ROOT/paper/clockfree_sorting_collider.omp
$ROOT/paper/omega_pnp_debugger.omp
$ROOT/paper/photon_pair_collider.omp
$ROOT/paper/causal_lightcone_entropy.omp
$ROOT/paper/lhc_silicon_collider.omp
$ROOT/paper/point_of_failure_collider.omp
$ROOT/paper/super_shannon_quantum_sorting.omp
$ROOT/paper/quantum_circuit_decoherence_lookahead.omp
$ROOT/paper/horizon_lookahead_admissible_idastar.omp
$ROOT/paper/super_shannon_dfs_hybrid_frontier.omp
$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.omp
$ROOT/paper/sp_cancellation_t3_quantum_sorting.omp
$ROOT/paper/millennium_math_collider.omp
$ROOT/paper/bsd_collider.omp
$ROOT/paper/ultrametric_bipartite_collider.omp
$ROOT/paper/open_kissing_collider.omp
$ROOT/paper/bsd_cassels_tate_4selmer.omp
$ROOT/paper/mcsp_witt_ghost_collider.omp
$ROOT/paper/matmul4x4_hensel_collider.omp
$ROOT/paper/su2_wilson_rg_tomography_collider.omp
$ROOT/paper/bsd_noncm_murmuration_harmonics.omp
$ROOT/paper/navier_stokes_biot_savart_collider.omp
$ROOT/paper/asymmetric_bipartite_witt_collider.omp
$ROOT/paper/ramsey_circulant_paley_collider.omp
$ROOT/paper/bsd_cubic_twist_3selmer.omp
$ROOT/paper/golomb_sidon_ruler_collider.omp
$ROOT/paper/hadamard_williamson_collider.omp
$ROOT/paper/van_der_waerden_schur_collider.omp
$ROOT/paper/collatz_2adic_parity_cycle_collider.omp
$ROOT/paper/abc_frey_szpiro_bsd_collider.omp
$ROOT/paper/pell_cf_class_number_collider.omp
$ROOT/paper/mertens_chebyshev_prime_collider.omp
$ROOT/paper/waring_sums_of_powers_collider.omp
$ROOT/paper/partition_ramanujan_congruence_collider.omp
$ROOT/paper/bsd_rank4_higher_derivatives.omp
$ROOT/paper/timeless_wheeler_dewitt_clock_collider.omp
$ROOT/paper/timeless_shape_dynamics_regge_collider.omp
$ROOT/paper/timeless_holographic_entanglement_space_collider.omp
$ROOT/paper/timeless_unified_action_intelligence_collider.omp
$ROOT/paper/timeless_constraint_relaxation_ai_collider.omp
$ROOT/paper/holographic_cone_n5_n6_gb10_collider.omp
$ROOT/paper/discrete_quantum_tur_collider.omp
$ROOT/paper/integer_welch_superposition_collider.omp
$ROOT/paper/timeless_block_ai_real_decoder.omp
$ROOT/paper/complete_n5_open_n6_holographic_cone_collider.omp
$ROOT/paper/omega_million_uring_collider.omp
$ROOT/paper/matmul_universal_lb.omp
$ROOT/paper/hec_n6_seven_new_facet_orbits.omp
$ROOT/paper/qec_stabilizer_world_records.omp
$ROOT/paper/matmul_dyadic_world_records.omp
$ROOT/paper/vpvnp_1pflop_collider.omp
$ROOT/paper/vpvnp_frontier_extensions.omp
$ROOT/paper/hec_n7_nine_new_facet_orbits.omp
$ROOT/paper/omega_hyper_circuit.omp
$ROOT/paper/substrate_intelligence_empirical_collider.omp
$ROOT/paper/vpvnp_borda_hilbert_frontier.omp
$ROOT/paper/andw_nine_cwc_world_records.omp
$ROOT/paper/ips_boolean_bridge.omp
$ROOT/paper/neural_timeless_om2_code_decoder.omp
$ROOT/paper/valiant_rigidity_barriers.omp
$ROOT/paper/cat0_metric_frontier.omp
$ROOT/paper/riemann_jensen_debruijn_newman_collider.omp
$ROOT/paper/smolensky_williams_ac0p.omp
$ROOT/paper/yang_mills_crossover_canyon_collider.omp
$ROOT/paper/hec_n8_five_new_facet_orbits.omp
$ROOT/paper/flag_k7_matrix_lifting.omp
$ROOT/paper/navier_stokes_dyadic_bkm_collider.omp
$ROOT/paper/yang_mills_su3_mass_gap_collider.omp
$ROOT/paper/gct_kronecker_spd_collider.omp
$ROOT/paper/bsd_higher_rank_regulator_collider.omp
$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.omp
$ROOT/paper/monotone_kw_razborov_tardos_collider.omp
$ROOT/paper/autocorr_sidon_sector_sdp.omp
$ROOT/paper/hodge_algebraic_cycles_collider.omp
$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.omp
$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.omp
$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.omp
$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.omp
$ROOT/paper/collatz_syracuse_steiner_cycle_collider.omp
$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.omp
$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.omp
$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp
$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.omp
$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp
$ROOT/paper/navier_stokes_high_shell_blowup_cert.omp
$ROOT/paper/boolean_multiplicative_complexity_exact_cert.omp
$ROOT/paper/omega_singularity_fabric.omp
$ROOT/paper/trillion_droid_om2_fabric.omp
$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.omp
$ROOT/paper/fmm_zt_additions_collider.omp
$ROOT/paper/brouwer_cwc_d12_world_records.omp
$ROOT/paper/signed_difference_sets_29_world_records.omp
$ROOT/paper/fmm_zt_additions_wave2_collider.omp
$ROOT/paper/omzk01_goldilocks_fp2_stark.omp
$ROOT/paper/labs_17_world_records_n228_268.omp
$ROOT/paper/labs_16_world_records_n270_300.omp
$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.omp
$ROOT/paper/butson_hadamard_bh46_bh74_6.omp
$ROOT/paper/labs_14_world_records_n318_391.omp
$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.omp
$ROOT/paper/labs_10_world_records_n204_537.omp
$ROOT/paper/omzk03_labs234_fp2_stark.omp
$ROOT/paper/butson_hadamard_bh122_6.omp
$ROOT/paper/labs_8_world_records_n235_442.omp
$ROOT/paper/omzk04_bh46_fp2_stark.omp
$ROOT/paper/omfhe03_labs235_depth2_bfv.omp
$ROOT/paper/can_ca333_t4_k24_v3_world_record.omp
$ROOT/paper/labs_7_world_records_n528_586.omp
$ROOT/paper/omzk05_bh122_fp2_stark.omp
$ROOT/paper/omzk06_can333_fp2_stark.omp
$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.omp
$ROOT/paper/butson_hadamard_bh202_6.omp
$ROOT/paper/butson_hadamard_bh110_bh146_6.omp
$ROOT/paper/can_ca270_t4_k18_v3_world_record.omp
$ROOT/paper/omzk07_labs586_fp2_stark.omp
$ROOT/paper/wormhole_world_network.omp
$ROOT/paper/holon_stabfid6b.omp
$ROOT/paper/holon_external_audit.omp
$ROOT/paper/holon_lorentz_gauge.omp
$ROOT/paper/holon_omega_bench.omp
$ROOT/paper/wormhole_cross_isa_dag.omp
$ROOT/paper/pfr_private_ai_zk.omp
$ROOT/paper/pfr_qldpc_hw.omp
$ROOT/paper/pfr_bcg_tr_35b.omp
$ROOT/paper/pfr_dropin_serve.omp
$ROOT/paper/wormhole_zk_fhe_world.omp
$ROOT/paper/butson_hadamard_bh190_6.omp
$ROOT/paper/can_ca887_t4_k23_v4_world_record.omp
$ROOT/paper/labs_high_merit_n225_n226_world_records.omp
$ROOT/paper/qls_six_maxcard_nonclassical_46_202.omp
$ROOT/paper/labs_n108_n118_direct_beats.omp
$ROOT/paper/butson_hadamard_bh242_6_nonkronecker.omp
$ROOT/paper/qecc_252_228_5_and_general_bh_qls_laws.omp
$ROOT/paper/pte10_eisenstein_ideal_world_record.omp
$ROOT/paper/can_ca335_k25_ca336_k26_t4_v3_world_records.omp
$ROOT/paper/qecc_252_210_7_d7_world_record.omp
$ROOT/paper/pte10_zsqrt6_class_number2_pair.omp
$ROOT/paper/pte10_zsqrt2_final_gap_world_record.omp
$ROOT/paper/qecc_252_220_6_d6_world_record.omp
$ROOT/paper/qecc_248_216_6_d6_world_record.omp
$ROOT/paper/fmm_3x3x9_r63_cr207_world_record.omp
$ROOT/paper/fmm_4x5x5_r76_cr251_world_record.omp
$ROOT/paper/fmm_3x3x10_r69_cr258_world_record.omp
$ROOT/paper/fmm_2x2xp_shared_u_quad_world_records.omp
$ROOT/paper/qecc_248_208_7_d7_world_record.omp
$ROOT/paper/qecc_252_204_8_d8_world_record.omp
$ROOT/paper/fmm_2x3xp_hyperoctahedral_triple_records.omp
$ROOT/paper/pte10_real_quadratic_pell_trio.omp
$ROOT/paper/labs_17_world_records_n314_n588.omp
$ROOT/paper/qecc_231_183_8_d8_world_record.omp
$ROOT/paper/omega_genesis_v1.omp
$ROOT/paper/can_t5_v3_ca904_ca770_world_records.omp
$ROOT/paper/circulant_ramanujan_sos_certificates.omp
$ROOT/paper/fmm_strict_rank_9x16x32_2685_world_records.omp
$ROOT/paper/butson_hadamard_bh38_10_zero_kronecker.omp
$ROOT/paper/bipartite_circulant_ramanujan_sos_maxima.omp
$ROOT/paper/fmm_parametric_6c_plus_r_quad_world_records.omp
$ROOT/paper/fmm_multi_axis_4way_quadrant_world_records.omp
$ROOT/paper/fmm_multi_kernel_two_sided_universality_records.omp
$ROOT/paper/fmm_octant_3axis_8way_quad_world_records.omp
$ROOT/paper/qecc_245_197_8_d8_world_record.omp
$ROOT/paper/can_t6_v2_ca249_k18_world_record.omp
$ROOT/paper/can_t6_v3_ca2441_k14_world_record.omp
$ROOT/paper/frobenius_metacyclic_ramanujan_group_ring_sos.omp
$ROOT/paper/can_t5_v3_ca1021_k18_world_record.omp
$ROOT/paper/can_t5_v3_ca962_k17_pigeonhole_bound.omp
$ROOT/paper/qecc_252_198_9_d9_quintuple_crown_world_record.omp
$ROOT/paper/pell_curve_infinite_real_quadratic_pte10_family.omp
$ROOT/paper/fmm_concavity_nonbinary_twin_sextant_monograph.omp
$ROOT/paper/quantum_designs_welch_gerzon_exact_cyclotomic.omp
$ROOT/paper/winograd_exact_rank_2x2x2_arbitrary_field_lean4.omp
$ROOT/paper/frobenius_abelianization_wall_ramanujan_tower_n222.omp
$ROOT/paper/fmm_exact_n6_structured_schemes_z_f2_lean4.omp
$ROOT/paper/quadratic_algebra_bilinear_rank_dichotomy_lean4.omp
$ROOT/paper/newman_polynomial_multiplicity_obstruction_salem_lean4.omp
$ROOT/paper/schur_weak_schur_dts_obstruction_lean4.omp
$ROOT/paper/qecc_d9_83_records_triad_flagship_monograph.omp
$ROOT/paper/lehmer_quintuple_root_impossibility_newman_lean4.omp
$ROOT/paper/ramsey_turan_mantel_exact_lean4.omp
$ROOT/paper/upper_general_exact_rank_6_arbitrary_field_lean4.omp
$ROOT/paper/littlewood_lehmer_septic_obstruction_parity_lean4.omp
$ROOT/paper/heisenberg_h3_ramanujan_classification_lean4.omp
$ROOT/paper/strict_char_split_ss2_rank6_f2_vs_rank5_lean4.omp
$ROOT/paper/euler_lps_padic_descent_forced_divisibility_lean4.omp
$ROOT/paper/can_t4_v3_ca327_k24_alphabet_fusion_world_record.omp
$ROOT/paper/simple_group_psl2_ramanujan_sos_klein_quartic_lean4.omp
$ROOT/paper/height2_borwein_erdelyi_kos_lehmer_m11_obstruction_lean4.omp
$ROOT/paper/pte12_zsqrt3_brahmagupta_infinite_family_lean4.omp
$ROOT/paper/can_t6_v3_ca3433_k17_composition_world_record.omp
$ROOT/paper/butson_hadamard_cyclotomic_parity_obstruction_bh34_10.omp
$ROOT/paper/can_t4_v3_ca333_k25_product_bound_world_record.omp
$ROOT/paper/universal_fmm_duality_brockett_dobkin_lean4.omp
$ROOT/paper/binary_polyhedral_sl2_ramanujan_2lift_sos_lean4.omp
$ROOT/paper/exceptional_spherical_design_tower_d4_e8_600cell_lean4.omp
$ROOT/paper/can_t3_v5_v6_v7_triad_world_records_lean4.omp
$ROOT/paper/height3_height4_bek_lehmer_staircase_lean4.omp
$ROOT/paper/symmetric_group_s5_cubic_quartic_ramanujan_sos_lean4.omp
$ROOT/paper/can_t3_v4_v8_power_of_two_triad_world_records_lean4.omp
$ROOT/paper/winograd_fiduccia_zalcstein_poly_rank_dichotomy_lean4.omp
$ROOT/paper/can_t3_v10_ca1868_k14_decimal_splitting_world_record.omp
$ROOT/paper/universal_eslp_half_fermat_parity_forced_divisibility_lean4.omp
$ROOT/paper/can_t2_v10_v7_decimal_septenary_twin_world_records_lean4.omp
$ROOT/paper/circulant_cyclic_group_algebra_rank_trichotomy_lean4.omp
$ROOT/paper/universal_cyclotomic_ngon_pte24_biquadratic_lean4.omp
$ROOT/paper/isoclinic_order48_gl2f3_2o_ramanujan_sos_lean4.omp
$ROOT/paper/can_t6_v3_ca3769_k18_50row_world_record_lean4.omp
$ROOT/paper/can_t3_v5_ca321_k33_agl15_symmetry_world_record.omp
$ROOT/paper/golay_doubling_barker_autocorrelation_parity_lean4.omp
$ROOT/paper/sharp_2transitive_order72_m9_agl1f9_ramanujan_dichotomy_lean4.omp
$ROOT/paper/can_t3_v10_v8_ca1672_55row_twin_world_records_lean4.omp
$ROOT/paper/can_t5_v3_ca902_k16_agl13_world_record_lean4.omp
$ROOT/paper/universal_padic_waring_descent_octonion_norm_lean4.omp
$ROOT/paper/delsarte_kissing_lp_a2_e8_leech24_lean4.omp
$ROOT/paper/can_t3_v11_ca1859_k13_undecimal_world_record_lean4.omp
$ROOT/paper/universal_paley_ramanujan_skew_hadamard_lean4.omp
$ROOT/paper/universal_alder_strassen_triangular_matrix_rank_lean4.omp
$ROOT/paper/can_t3_v12_ca2898_k15_duodecimal_world_record_lean4.omp
$ROOT/paper/hoffman_singleton_moore_graphs_ramanujan_lean4.omp
$ROOT/paper/can_t3_v14_ca3370_k12_tetradecimal_world_record_lean4.omp
$ROOT/paper/universal_pell_brahmagupta_fermat1657_lean4.omp
$ROOT/paper/strassen_laderman_asymptotic_exponent_hierarchy_lean4.omp
$ROOT/paper/mordell_elliptic_curves_quadratic_reciprocity_lean4.omp
$ROOT/paper/quantum_stabilizer_bounds_infinite_hamming_family_lean4.omp
$ROOT/paper/fermat_infinite_descent_flt4_congruent1_lean4.omp
$ROOT/paper/generalized_friendship_shrikhande_cospectral_srg16_lean4.omp
$ROOT/paper/butson_hadamard_qft_universal_algebra_lean4.omp
$ROOT/paper/extended_binary_golay24_steiner_s5824_constructive_lean4.omp
$ROOT/paper/weyl_heisenberg_prime_mub_gauss_sum_lean4.omp
$ROOT/paper/extended_ternary_golay12_steiner_s5612_constructive_lean4.omp
$ROOT/paper/quaternion_bilinear_rank_dichotomy_lean4.omp
$ROOT/paper/height5_height6_height10_bek_lehmer_staircase_lean4.omp
$ROOT/paper/fmm_six_lille_world_records_dyadic_collapse_lean4.omp
$ROOT/paper/chebyshev_newton_real_ideal_pte36_lean4.omp
$ROOT/paper/height15_height20_bek_lehmer_quartic_collapse_lean4.omp
$ROOT/paper/klein_quartic_psl2f7_cubic_quartic_ramanujan_sos_lean4.omp
$ROOT/paper/fmm_six_lille_world_records_nonunit_quadrant_lean4.omp
$ROOT/paper/can_t3_v10_ca2545_k25_decimal_monotonicity_world_record_lean4.omp
$ROOT/paper/can_t3_v16_ca6374_k19_hexadecimal_world_record_lean4.omp
$ROOT/paper/fmm_six_lille_world_records_twosided_dyadic_lean4.omp
$ROOT/paper/fmm_six_lille_world_records_universal_ring_zt_lean4.omp
$ROOT/paper/fmm_six_lille_world_records_twin_isorank_dyadic_lean4.omp
$ROOT/paper/qecc_189_131_10_first_d10_codetables_world_record_lean4.omp
$ROOT/paper/icosahedral_a5xz2_order120_cubic_quartic_ramanujan_sos_lean4.omp
$ROOT/paper/height25_height30_bek_lehmer_quintic_collapse_lean4.omp
$ROOT/paper/height40_height50_bek_lehmer_sextic_collapse_lean4.omp
$ROOT/paper/can_t3_v10_ca2568_k28_decimal_row_algebra_world_record_lean4.omp
$ROOT/paper/can_t3_v10_ca2555_k27_decimal_column_subset_world_record_lean4.omp
$ROOT/paper/can_t3_v10_ca2550_k26_decimal_dihedral_world_record_lean4.omp
$ROOT/paper/can_t3_v14_ca5236_k19_tetradecimal_derived_fiber_world_record_lean4.omp
$ROOT/paper/universal_arbitrary_height_lehmer_scaling_heptic_collapse_lean4.omp
$ROOT/paper/fmm_zt_silicon_lowering_grace20_neon_gb10_hmma_lean4.omp
$ROOT/paper/psl2f8_order504_cubic_quartic_ramanujan_sos_lean4.omp
$ROOT/paper/fmm_four_unbeaten_lille_world_records_zt_gb10_hmma_lean4.omp
$ROOT/paper/qecc_252_192_10_twelve_d10_codetables_world_records_lean4.omp
$ROOT/paper/ss2_f4_rank5_cardinality_dichotomy_lean4.omp
$ROOT/paper/universal_structured_fmm_bounds_dual_dichotomy_lean4.omp
"

for c in $CAPSULES; do
  if [ ! -f "$c" ]; then
    echo "FAIL: missing capsule $c" >&2
    exit 61
  fi
done

{ printf 'HTML'; cat $CAPSULES; } | "$ROOT/build/omsci_library_gen" > "$ROOT/docs/index.html"
{ printf 'CSS1'; cat $CAPSULES; } | "$ROOT/build/omsci_library_gen" > "$ROOT/docs/owl-library.css"
{ printf 'SCRP'; cat $CAPSULES; } | "$ROOT/build/omsci_library_gen" > "$ROOT/docs/owl-search.js"
{ printf 'JSON'; cat $CAPSULES; } | "$ROOT/build/omsci_library_gen" > "$ROOT/docs/library.json"

echo "OWL_LIBRARY_SYNC: PASS (docs/index.html, docs/owl-library.css, docs/owl-search.js, docs/library.json)"

python3 - "$ROOT/docs/index.html" "$ROOT/docs/library.json" <<'PYCHK'
import json, re, sys
html = open(sys.argv[1]).read()
meta = json.load(open(sys.argv[2]))
chambers = re.findall(r'<section class="owl-chamber">(.*?)</section>', html, re.S)
cards = [c for ch in chambers for c in re.findall(r'<article class="owl-card">.*?</article>', ch, re.S)]
assert len(cards) == meta["total_papers"], f"CHAMBER CARD MISMATCH: {len(cards)} vs {meta['total_papers']}"
for i, c in enumerate(cards):
    assert re.search(r'<span class="owl-num">PAPER \d+</span>', c), f"Card {i} missing PAPER NNN owl-num span!"
print(f"OWL_CHAMBER_CARD_ASSERT: PASS ({len(cards)}/{meta['total_papers']} cards inside chambers, all PAPER NNN)")
PYCHK
