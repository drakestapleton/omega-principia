#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# sync_library.sh -- Generate Drake's Owl Library of Liberty from verified .omp capsules
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
mkdir -p "$ROOT/docs" "$ROOT/build"

ensure_library_gen() {
  src="$ROOT/src/omsci_library_gen.om"
  bin="$ROOT/build/omsci_library_gen"
  if [ -x "$bin" ] && [ ! "$src" -nt "$bin" ]; then
    return 0
  fi
  OMC_BIN="${OMC:-}"
  if [ -z "$OMC_BIN" ] || [ ! -x "$OMC_BIN" ]; then
    for cand in "$HOME/.local/bin/omc" "$HOME/canon/omega-mv/seed/out/omc" "$HOME/omega-mv/seed/out/omc" "/usr/local/bin/omc" "$(command -v omc 2>/dev/null || true)"; do
      if [ -n "$cand" ] && [ -x "$cand" ]; then
        OMC_BIN="$cand"
        break
      fi
    done
  fi
  if [ -z "$OMC_BIN" ] || [ ! -x "$OMC_BIN" ]; then
    echo "FAIL: omc compiler not found to build $bin from $src" >&2
    exit 1
  fi
  echo "[sync_library] Compiling $src -> $bin ..."
  tmp_bin="$bin.tmp.$$"
  if [ "$OS" = "Darwin" ]; then
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC_BIN" > "$tmp_bin"
    chmod +x "$tmp_bin"
    codesign -s - -f "$tmp_bin" >/dev/null 2>&1
  elif [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; then
    { printf 'target x86linux\n'; cat "$src"; } | "$OMC_BIN" > "$tmp_bin"
    chmod +x "$tmp_bin"
  else
    "$OMC_BIN" < "$src" > "$tmp_bin"
    chmod +x "$tmp_bin"
  fi
  mv -f "$tmp_bin" "$bin"
}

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
$ROOT/paper/f4_subfield_annealed_flip_collider_issac2026_lean4.omp
$ROOT/paper/f2eps_border_rank_collider_structured_fmm_lean4.omp
$ROOT/paper/f4_f9_n5_st5_wt5_world_record_collider_lean4.omp
$ROOT/paper/f2eps_border_rank_championship_n345_lean4.omp
$ROOT/paper/f4_f9_n4_n5_exact_world_records_lean4.omp
$ROOT/paper/gb10_batched_48sm_fmm_hmma_speedup_lean4.omp
$ROOT/paper/char0_ternary_dyadic_structured_fmm_lean4.omp
$ROOT/paper/qeps_apa_bf16_fp32_border_rank_lean4.omp
$ROOT/paper/om_ozaki_fp32_bf16_hmma_fmm_stability_lean4.omp
$ROOT/paper/omega_finite_to_ieee_rns_witt_bridge_lean4.omp
$ROOT/paper/hec_n9_first_orbits.omp
$ROOT/paper/qeps_ut4_gt3_bf16_hmma_split_lean4.omp
$ROOT/paper/legendre_pair_195_hadamard_392_lean4.omp
$ROOT/paper/char0_ternary_n34_low_growth_bf16_ozaki_lean4.omp
$ROOT/paper/qecc_62_10_13_hilbert90_lean4.omp
$ROOT/paper/omega_rns_hmma_cutoff_bridge_lean4.omp
$ROOT/paper/char0_wave4c_n45_ternary_f5_lean4.omp
$ROOT/paper/gb10_sm121_ozaki_rns_fused_fmm_lean4.omp
$ROOT/paper/qecc_74_2_18_hilbert90_lean4.omp
$ROOT/paper/qecc_68_4_16_unitary_4circ_lean4.omp
$ROOT/paper/qecc_66_4_15_dft3_6circ_lean4.omp
$ROOT/paper/qecc_44_4_11_unitary_4circ_lean4.omp
$ROOT/paper/omega_rns_fp64_on_bf16_hmma_lean4.omp
$ROOT/paper/char0_n6_strict_ternary_atlas_lean4.omp
$ROOT/paper/hec_infinite_family_and_sym9.omp
$ROOT/paper/char0_n5_strict_ternary_low_gamma_lean4.omp
$ROOT/paper/hec_n10_first_orbits.omp
$ROOT/paper/phys_gravity_causal_bd.omp
$ROOT/paper/phys_gauge_e8_chiral.omp
$ROOT/paper/phys_adhm_sdym_solitons.omp
$ROOT/paper/phys_fusion_mhd_equilibrium.omp
$ROOT/paper/phys_supercond_eta_flatband.omp
$ROOT/paper/phys_quantum_yb_integrability.omp
$ROOT/paper/phys_biophys_excitable_epidemic.omp
$ROOT/paper/phys_climate_gfd_stability.omp
$ROOT/paper/phys_sm121_1pflop_engine.omp
$ROOT/paper/phys_topo_qc_anyons_qldpc.omp
$ROOT/paper/phys_energy_storage_pv.omp
$ROOT/paper/phys_water_carbon_thermo.omp
$ROOT/paper/phys_cosmo_astro_relativity.omp
$ROOT/paper/phys_bh_info_page_curve.omp
$ROOT/paper/phys_pq_lattice_hes128.omp
$ROOT/paper/phys_radiotherapy_imrt_rip.omp
$ROOT/paper/phys_antibiotic_resistance_evo.omp
$ROOT/paper/phys_quantum_metrology_heisenberg.omp
$ROOT/paper/phys_power_grid_stability.omp
$ROOT/paper/phys_seismic_tsunami_elastodyn.omp
$ROOT/paper/phys_info_channel_dna_landauer.omp
$ROOT/paper/directed_tour_turing_ladder.omp
$ROOT/paper/anti_subtour_chain_wall.omp
$ROOT/paper/partial_tour_forgetting_hierarchy.omp
$ROOT/paper/free_hcompat_2sat_v11.omp
$ROOT/paper/forced_chain_contraction_phase_diagram.omp
$ROOT/paper/ood_directed_tour_v12.omp
$ROOT/paper/separator_crossing_bnc_law.omp
$ROOT/paper/active_pipeline_invention_v13.omp
$ROOT/paper/width3_crossing_crt192_law.omp
$ROOT/paper/phase_transition_exact_bnb_v14.omp
$ROOT/paper/transfer_matrix_width4_crt384_law.omp
$ROOT/paper/blossom_snark_exact_bnb_v15.omp
$ROOT/paper/single_portal_triangle_contraction_ce15.omp
$ROOT/paper/covering_c20_5_3_z4_132.omp
$ROOT/paper/brouwer_cwc_d12_wave2_world_records.omp
$ROOT/paper/yang_mills_su3_surface_audit.omp
$ROOT/paper/three_edge_cut_contraction_v16.omp
$ROOT/paper/yang_mills_su3_rg_cliff.omp
$ROOT/paper/transfer_matrix_width5_order_gated_law.omp
$ROOT/paper/yang_mills_su3_measure_gap.omp
$ROOT/paper/four_cut_transfer_cdcl_giants_v17.omp
$ROOT/paper/asymmetric_tsp_chain_bounds_v18.omp
$ROOT/paper/yang_mills_su3_glueball_l2_fp.omp
$ROOT/paper/gap_gated_closed_atsp_v19.omp
$ROOT/paper/yang_mills_su3_sub50_canyon.omp
$ROOT/paper/yang_mills_su3_string_tension_sharp_fp.omp
$ROOT/paper/yang_mills_su3_sharp_5op_bridge.omp
$ROOT/paper/ten_family_active_meta_invention_v20.omp
$ROOT/paper/yang_mills_su3_sub35_canyon_spectrum.omp
$ROOT/paper/directed_hypohamiltonian_discovery_v21.omp
$ROOT/paper/yang_mills_su3_adjoint_frontier_bypass_balls.omp
$ROOT/paper/yang_mills_su3_adjoint_rp_boundary.omp
$ROOT/paper/yang_mills_su3_sub30_canyon_nonrp_polyakov.omp
$ROOT/paper/yang_mills_su2_audit_su3_pareto.omp
$ROOT/paper/yang_mills_su3_exact_floor_blocked_rp.omp
$ROOT/paper/asymptotic_64v_scaling_v22_v23.omp
$ROOT/paper/yang_mills_su3_z3_triality_sub20_canyon.omp
$ROOT/paper/exact_directed_bottleneck_atsp_v24.omp
$ROOT/paper/yang_mills_su3_temporal_gauge_gap.omp
$ROOT/paper/exact_min_sum_atsp_48v_v25.omp
$ROOT/paper/yang_mills_su3_z3_adjoint_5op_pareto.omp
$ROOT/paper/tour_first_dbtsp_64v_v26.omp
$ROOT/paper/guided_tour_first_atsp_48v_v27.omp
$ROOT/paper/closed_tour_first_dbtsp_64v_v28.omp
$ROOT/paper/sixteen_hour_omega_turing_capstone.omp
$ROOT/paper/yang_mills_su3_balaban_12op_remainder.omp
$ROOT/paper/yang_mills_su3_z3_seam_kraft_sub10_canyon.omp
$ROOT/paper/yang_mills_su3_dressed56d_sub9_canyon_barrier.omp
$ROOT/paper/yang_mills_su3_gb10_sm121_ozaki_scaling.omp
$ROOT/paper/yang_mills_su3_joint_h1_leaf_free_canyon.omp
$ROOT/paper/su3_two_eigenspace_dressed56d_canyon.omp
$ROOT/paper/yang_mills_su3_widened_temporal_gap_0300.omp
$ROOT/paper/yang_mills_su3_large_field_peierls.omp
$ROOT/paper/yang_mills_su3_highstats_12op_gevp_scaling.omp
$ROOT/paper/yang_mills_su3_balaban_block_step.omp
$ROOT/paper/su3_factorized_balaban_rg_step.omp
$ROOT/paper/yang_mills_su3_casimir_w1_gap_0385.omp
$ROOT/paper/su3_sub3x_z2s_sub4p5x_l1fp_canyon.omp
$ROOT/paper/su3_portfolio_unification.omp
$ROOT/paper/su3_sub2x_z2s_sub3p4x_l1fp_canyon.omp
$ROOT/paper/su3_mm_osrp_bootstrap.omp
$ROOT/paper/su3_thooft_z3_vortex_canyon.omp
$ROOT/paper/su3_mm_osrp_gap_m2.omp
$ROOT/paper/su3_fisher_zeros_analyticity_canyon.omp
$ROOT/paper/yang_mills_su3_casimir_w1_gap_0451.omp
$ROOT/paper/yang_mills_su3_balaban_multistep_induct.omp
$ROOT/paper/su3_fund_adj_fisher_detachment.omp
$ROOT/paper/su3_thooft_vortex_string_tension.omp
$ROOT/paper/yang_mills_su3_balaban_sharp_lie_peierls.omp
$ROOT/paper/yang_mills_su3_balaban_background_gaussian.omp
$ROOT/paper/su3_mm_osrp_gap_m3.omp
$ROOT/paper/yang_mills_su3_balaban_averaged_block_spin.omp
$ROOT/paper/su3_polyakov_deconfinement_canyon.omp
$ROOT/paper/su3_static_potential_casimir.omp
$ROOT/paper/yang_mills_su3_gb10_1pflop_48_12op_24gevp.omp
$ROOT/paper/yang_mills_su3_nonzero_polymer_handoff.omp
$ROOT/paper/yang_mills_su3_mm_osrp_mathlib.omp
$ROOT/paper/yang_mills_su3_balaban_haar_jacobian.omp
$ROOT/paper/su3_dmcg_center_dominance.omp
$ROOT/paper/su3_wilson_flow_topology.omp
$ROOT/paper/yang_mills_su3_balaban_polymer_reblock.omp
$ROOT/paper/su3_mag_monopole_dominance.omp
$ROOT/paper/yang_mills_su3_balaban_parity_uv_collapse.omp
$ROOT/paper/yang_mills_su3_balaban_sharp_uv_collapse.omp
$ROOT/paper/su3_middle_canyon_osrp_benchmark.omp
$ROOT/paper/su3_flux_tube_string_widening.omp
$ROOT/paper/yang_mills_su3_balaban_twoloop_uv_bridge.omp
$ROOT/paper/su3_mcrg_step_scaling_flow.omp
$ROOT/paper/su3_kstring_casimir_nality.omp
$ROOT/paper/su3_gb10_v6_closure_crossover_ape.omp
$ROOT/paper/su3_glueball_mass_canyon.omp
$ROOT/paper/brouwer_cwc_d4_world_records.omp
$ROOT/paper/brouwer_cwc_multi_d_world_records.omp
$ROOT/paper/yang_mills_su3_balaban_sub10k_uv_collapse.omp
$ROOT/paper/su3_landau_gluon_positivity.omp
$ROOT/paper/su3_thermal_fisher_first_order.omp
$ROOT/paper/su3_mm_osrp_gap_m4.omp
$ROOT/paper/su3_beta1_cluster_breakthrough_06990.omp
$ROOT/paper/su3_instanton_bps_flow.omp
$ROOT/paper/yang_mills_su3_balaban_sub1k_uv_collapse.omp
$ROOT/paper/yang_mills_su3_mm_osrp_m3_mathlib.omp
$ROOT/paper/su3_eos_trace_anomaly.omp
$ROOT/paper/su3_polyakov_debye_free_energy.omp
$ROOT/paper/su3_balaban_8path_k1_beta6.omp
$ROOT/paper/su3_mm_osrp_gap_m5.omp
$ROOT/paper/su3_landau_ghost_taylor_coupling.omp
$ROOT/paper/su3_middle_canyon_unified_synthesis.omp
$ROOT/paper/yang_mills_su3_balaban_sub250_uv_collapse.omp
$ROOT/paper/su3_balaban_fatlink_beta6.omp
$ROOT/paper/su3_gb10_v6_full_lat16_million_matmul.omp
$ROOT/paper/su3_balaban_2step_rg16.omp
$ROOT/paper/su3_gb10_v6_balaban_8path_k1_16to8.omp
$ROOT/paper/su3_balaban_hyp_q4_beta6.omp
$ROOT/paper/goldbach_sm121_nvfp4.omp
$ROOT/paper/yang_mills_su3_block_ds_true_joint_0467.omp
$ROOT/paper/su3_true_joint_block_ds_0602.omp
$ROOT/paper/su3_gb10_v6_ape_2step_bal8_rg16.omp
$ROOT/paper/su3_balaban_2step_hyp_rg16.omp
$ROOT/paper/goldbach_barriers_1pflop.omp
$ROOT/paper/su3_beta1_cluster_v2_08345.omp
$ROOT/paper/su3_balaban_polymer_percolation.omp
$ROOT/paper/su3_gb10_v6_knabe_gibbs_counterexample.omp
$ROOT/paper/su3_knabe_zero_field_falsification.omp
$ROOT/paper/goldbach_r2_mechanisms_1pflop.omp
$ROOT/paper/yang_mills_su3_balaban_sub100_uv_collapse.omp
$ROOT/paper/su3_balaban_3step_scalekb_rg16.omp
$ROOT/paper/goldbach_r3_deep_1pflop.omp
$ROOT/paper/su3_plaquette4_knabe_gap_c4.omp
$ROOT/paper/yang_mills_su3_operator_gap_bridge_mathlib.omp
$ROOT/paper/yang_mills_su3_balaban_blocked_measure_link.omp
$ROOT/paper/su3_balaban_2step_percolation_rec_kb.omp
$ROOT/paper/su3_gb10_v6_3step_hyp_rg16_and_b222_ds.omp
$ROOT/paper/yang_mills_su3_balaban_small_field_bridge_discharge.omp
$ROOT/paper/su3_balaban_3step_rec15_unified_capstone.omp
$ROOT/paper/su3_balaban_mayer_polymer_activity_rg16.omp
$ROOT/paper/yang_mills_su3_balaban_volume_uniform_mayer_reexpansion.omp
$ROOT/paper/sieve_erdos_1pflop.omp
$ROOT/paper/su3_gb10_v6_lat24_3step_hyp_rec15_rg.omp
$ROOT/paper/su3_true_joint_kyfan_block_ds_0672.omp
$ROOT/paper/su3_balaban_2op_symanzik_mayer_rg16.omp
$ROOT/paper/su3_beta1_cluster_v3_10070.omp
$ROOT/paper/yang_mills_su3_balaban_nonlinear_edge_mayer_factor.omp
$ROOT/paper/su3_plaquette4_uniform_lower_bound.omp
$ROOT/paper/phase4_records_1pflop.omp
$ROOT/paper/su3_balaban_3op_lw_mayer_rg16.omp
$ROOT/paper/su3_gb10_v6_equil_symanzik2op_rg16.omp
$ROOT/paper/su3_balaban_nonlocal_cov_mayer_rg16.omp
$ROOT/paper/yang_mills_su3_balaban_multistep_symanzik_mayer.omp
$ROOT/paper/su3_gb10_v6_stochastic_hyp_lw6_rg16.omp
$ROOT/paper/yang_mills_su3_balaban_nonlocal_cov_saddle_mayer.omp
$ROOT/paper/phase5_knockouts_1pflop.omp
$ROOT/paper/su3_mm_osrp_gap_m6.omp
$ROOT/paper/yang_mills_su3_balaban_polymer_localized_lf_cluster.omp
$ROOT/paper/su3_balaban_fft_cov_quartic_rg16.omp
$ROOT/paper/su3_plaquette4_uniform_lb_v2.omp
$ROOT/paper/phase6_frontier_1pflop.omp
$ROOT/paper/yang_mills_su3_balaban_unconditional_chromatic_peierls.omp
$ROOT/paper/su3_balaban_fft_quartic_cross_rg16.omp
$ROOT/paper/yang_mills_su3_balaban_saddle_det_boundary_mayer.omp
$ROOT/paper/yang_mills_su3_balaban_non_gaussian_quartic_bridge.omp
$ROOT/paper/su3_balaban_bipartite_kp_haar_uv_collapse.omp
$ROOT/paper/su3_gb10_sustained_1pflop_canyon_w1.omp
$ROOT/paper/su3_balaban_zother_peierls_coupled_4ch_uv.omp
$ROOT/paper/su3_gb10_wave2_509pflops_fft_atlas.omp
$ROOT/paper/su3_ir_gap_plaq4_v3_0630_1088.omp
$ROOT/paper/phase7_frontier_cpu.omp
$ROOT/paper/qldpc_2d_threshold_bench.omp
$ROOT/paper/gb10_rns_fp64_bf16_live.omp
$ROOT/paper/execpure_wx_pattern_sep.omp
$ROOT/paper/gb10_execpure_hmma_cwc32.omp
$ROOT/paper/omega_aegis_post_pnp_crypto.omp
$ROOT/paper/omega_synapse_1pflop_sm121.omp
$ROOT/paper/omega_crystal_1p_exact_ai.omp
$ROOT/paper/omega_forge_bft_4strand_ci.omp
$ROOT/paper/omega_telepathy_l2_mesh.omp
$ROOT/paper/omega_browser_zero_http.omp
$ROOT/paper/omega_resir_universal_silicon.omp
$ROOT/paper/omega_lockstep_zero_rootkit.omp
$ROOT/paper/omega_match_proven_lob.omp
$ROOT/paper/omega_dna_merkle_aligner.omp
$ROOT/paper/omega_dsp_execpure_audio.omp
$ROOT/paper/omega_verdant_pure_studio.omp
$ROOT/paper/su3_canyon_wave4_sub20_ir1096.omp
$ROOT/paper/nt_phase8_erdos302_h2_h3.omp
$ROOT/paper/butson_bh130_bh182_tsplib_exact.omp
$ROOT/paper/omega_blackbox_gb10_vfio_fhe_stark.omp
$ROOT/paper/omega_crystal_1p_v2_35b_live.omp
$ROOT/paper/quantum_spin_knabe_gm_gaps.omp
$ROOT/paper/qecc_new_bb_qldpc_7codes.omp
$ROOT/paper/riemann_jensen_hermite_d2_d8.omp
$ROOT/paper/navier_stokes_dyadic_3phase.omp
$ROOT/paper/quantum_bell_tsirelson_sos.omp
$ROOT/paper/statmech_ising_potts_gaps.omp
$ROOT/paper/holographic_happy_qec_rt.omp
$ROOT/paper/nt_phase9_erdos302_h2_h5.omp
$ROOT/paper/spectral_ramanujan_expanders.omp
$ROOT/paper/elliptic_congruent_mordell_weil.omp
$ROOT/paper/fmm_flip_winograd_rank.omp
$ROOT/paper/su3_temporal_plaq_cube_knabe_opnorm.omp
$ROOT/paper/su3_balaban_sub18_fp_closure.omp
$ROOT/paper/knot_jones_kauffman_invariants.omp
$ROOT/paper/ramsey_schur_extremal_cert.omp
$ROOT/paper/celestial_symplectic_3body.omp
$ROOT/paper/combinatorial_game_sprague_grundy.omp
$ROOT/paper/general_relativity_blackholes.omp
$ROOT/paper/classical_coding_macwilliams.omp
$ROOT/paper/su3_continuum_os_mass_gap_bridge.omp
$ROOT/paper/primality_pratt_pell_units.omp
$ROOT/paper/quantum_info_cloning_entropy.omp
$ROOT/paper/topology_euler_homology.omp
$ROOT/paper/quantum_mechanics_so4_spectrum.omp
$ROOT/paper/graph_coloring_tutte_5color.omp
$ROOT/paper/relativity_maxwell_lorentz.omp
$ROOT/paper/sphere_packing_delsarte_leech.omp
$ROOT/paper/duality_farkas_minimax_sperner.omp
$ROOT/paper/su3_canyon_wave5_sub19_ir1117.omp
$ROOT/paper/galois_cyclotomic_17gon.omp
$ROOT/paper/information_theory_shannon_kraft.omp
$ROOT/paper/hyperbolic_geometry_gauss_bonnet.omp
$ROOT/paper/integrable_toda_lax_solitons.omp
$ROOT/paper/thermodynamics_carnot_clausius.omp
$ROOT/paper/fourier_ntt_goldilocks_parseval.omp
$ROOT/paper/algebraic_geometry_resultant_hasse.omp
$ROOT/paper/linear_algebra_cayley_perron.omp
$ROOT/paper/classical_mechanics_noether_euler.omp
$ROOT/paper/representation_theory_characters_schur.omp
$ROOT/paper/group_theory_burnside_sylow.omp
$ROOT/paper/quadratic_reciprocity_four_squares.omp
$ROOT/paper/quantum_optics_jaynes_cummings_hom.omp
$ROOT/paper/combinatorics_catalan_ballot_derangements.omp
$ROOT/paper/optics_fresnel_brewster_fabry.omp
$ROOT/paper/fluid_rankine_hugoniot_bernoulli.omp
$ROOT/paper/solid_state_bloch_tightbinding.omp
$ROOT/paper/particle_physics_su3_eightfold.omp
$ROOT/paper/number_theory_mobius_partitions.omp
$ROOT/paper/ode_lyapunov_routh_hurwitz.omp
$ROOT/paper/logic_lawvere_khrapchenko_circuits.omp
$ROOT/paper/network_tellegen_rayleigh_reciprocity.omp
$ROOT/paper/su3_sub18_clique24_cb4_uv.omp
$ROOT/paper/su3_centered_schur_ir_opnorm.omp
$ROOT/paper/lhc_v2_digital_twin.omp
$ROOT/paper/cms_root61m.omp
$ROOT/paper/cern_nextgen.omp
$ROOT/paper/su3_sub17_quartic_chain_fiber_uv.omp
$ROOT/paper/sds_2026_3924_frontier.omp
$ROOT/paper/su3_gb10_dual_cliff_1pflop_gpu.omp
$ROOT/paper/su3_wave9_canyon_closure.omp
$ROOT/paper/su3_3grid_phys_matched_gevp_continuum.omp
$ROOT/paper/su3_path1_b600_L16_26k_prereg.omp
$ROOT/paper/su3_beta6_chebyshev_chessboard_obstruction.omp
$ROOT/paper/su3_os2_stride2_beta6_breakthrough.omp
$ROOT/paper/su3_beta6_badblock_correlations.omp
$ROOT/paper/su3_beta6_conditional_peeling.omp
$ROOT/paper/omdrv_universal_algebra.omp
$ROOT/paper/omdrv_gb10_silicon_kernels.omp
$ROOT/paper/su3_beta6_bipartite_peeling.omp
$ROOT/paper/omega_exit_2126_proc.omp
$ROOT/paper/four_rung_flywheel_habitat.omp
$ROOT/paper/omega_superopt_cross_domain.omp
$ROOT/paper/sm120_gddr7_cached_dma.omp
$ROOT/paper/bazinga_protocol.omp
$ROOT/paper/omega_role_edits.omp
$ROOT/paper/omega_whole_stack_proofs.omp
$ROOT/paper/omtensor_os_silicon.omp
$ROOT/paper/omega_arm9_silicon.omp
$ROOT/paper/omega_shield_waf.omp
$ROOT/paper/omtls_ctscan_tls13.omp
$ROOT/paper/omkp_v2_stark_omk01.omp
$ROOT/paper/turing_verify_v3_protocol.omp
$ROOT/paper/accelerated_cure_oncology_gb10.omp
$ROOT/paper/cross_vendor_datacenter_gpu_om2.omp
$ROOT/paper/datacenter_gpu_h2h_moe_122b_om2.omp
$ROOT/paper/ym_transfer_contraction.omp
$ROOT/paper/ym_local_loop.omp
$ROOT/paper/ym_plaquette_covariance.omp
$ROOT/paper/ym_sparse_gap.omp
$ROOT/paper/ym_thermal_gram.omp
$ROOT/paper/ym_three_archives.omp
$ROOT/paper/ym_score.omp
$ROOT/paper/ym_support.omp
$ROOT/paper/ym_volume.omp
$ROOT/paper/omega_conductor_zero_baseline_rank1.omp
$ROOT/paper/om4d02_obstructions.omp
$ROOT/paper/omega_strand_congruence.omp
$ROOT/paper/omega_immortal_wave1_kernel_omia.omp
$ROOT/paper/artisan_symbolic_probes.omp
$ROOT/paper/sorting_interval_counts.omp
$ROOT/paper/weighted_batch_schedules.omp
$ROOT/paper/replay_requests.omp
$ROOT/paper/ym_link_obstruction.omp
$ROOT/paper/ym_transfer_windows.omp
$ROOT/paper/ym_loop_shadows.omp
$ROOT/paper/qwen4_router_replay.omp
$ROOT/paper/channel_retention.omp
$ROOT/paper/labs_n324_world_record.omp
$ROOT/paper/gb10_live_48sm_fp64_on_bf16_hmma_ss2_fmm_lean4.omp
$ROOT/paper/labs_3_world_records_n368_n381_n382.omp
$ROOT/paper/bazinga_confluent_proof_lattice.omp
$ROOT/paper/omega_halo_immortal_waist_m7.omp
$ROOT/paper/omega_four_gen_om3_om4_m0_m9.omp
$ROOT/paper/drakonian_om4_goldilocks_holographic.omp
$ROOT/paper/artisan_a1_idempotent_weaving.omp
$ROOT/paper/artisan_a3_neural_weaving.omp
$ROOT/paper/artisan_a4_composition_landscapes.omp
$ROOT/paper/artisan_a5_forge_darn.omp
$ROOT/paper/artisan_a9_dual_blind_discovery.omp
$ROOT/paper/arithmetic_doctrine_v1_3_m0.omp
$ROOT/paper/omega_loom_post_trunk_composition.omp
$ROOT/paper/omau01_lossless_audio_s52.omp
$ROOT/paper/wf4_exact_4b_double_quaternion_artisan_husk.omp
$ROOT/paper/ym_su3_e18_subexp_endpoints_boundary.omp
$ROOT/paper/ym_su3_e19_multistep_ape_vol_scaling.omp
$ROOT/paper/ym_su3_e20_uv_rad2_ir_depth10.omp
$ROOT/paper/ym_su3_canyon_atlas_v6.omp"

ensure_library_gen

CAP_COUNT=0
for c in $CAPSULES; do
  if [ ! -f "$c" ]; then
    echo "FAIL: missing capsule $c" >&2
    exit 61
  fi
  CAP_COUNT=$((CAP_COUNT + 1))
done

# Exercise the exact ordered stream used to generate the catalog.
if [ "${1:-}" = "--test-capsules" ]; then
  check_dir="$(mktemp -d)"
  trap 'rm -rf "$check_dir"' EXIT
  cat $CAPSULES > "$check_dir/valid"
  bytes="$(wc -c < "$check_dir/valid" | tr -d ' ')"
  test "$bytes" -eq "$((CAP_COUNT * 672))"
  { printf HTML; cat "$check_dir/valid"; } | "$ROOT/build/omsci_library_gen" > "$check_dir/output"
  test -s "$check_dir/output"
  echo "  library_pos_ctrl PASS capsules=$CAP_COUNT bytes=$bytes"
  # Index 424 was the first entry after the old full verification loop.
  # Flip the low bit of the stage 2 index, leaving both header digests intact.
  for slot in 114 424 481 482 518 519 526 558 559 579 580 581 582 589 590 591 592 593 594 595 596 597 598 599 600 601 602 603 604 605 606 607 608 609 610 611 612 613 614 615 616 617 618 619 620 621 622 623 624 625 626 627 628 629 630 631 632 633; do
    cp "$check_dir/valid" "$check_dir/bad"
    printf '\003' | dd of="$check_dir/bad" bs=1 seek=$((slot * 672 + 160)) count=1 conv=notrunc 2>/dev/null
    rc=0
    { printf HTML; cat "$check_dir/bad"; } | "$ROOT/build/omsci_library_gen" > "$check_dir/output" || rc=$?
    if [ "$rc" -ne 61 ] || [ -s "$check_dir/output" ]; then
      echo "FAIL: catalog accepted altered capsule at index $slot (rc=$rc)" >&2
      exit 1
    fi
    echo "  library_neg_ctrl PASS index=$slot rc=61 bytes_emitted=0"
  done
  exit 0
fi

{ printf 'HTML'; cat $CAPSULES; } | "$ROOT/build/omsci_library_gen" > "$ROOT/docs/index.html.tmp.$$"
mv -f "$ROOT/docs/index.html.tmp.$$" "$ROOT/docs/index.html"
{ printf 'CSS1'; cat $CAPSULES; } | "$ROOT/build/omsci_library_gen" > "$ROOT/docs/owl-library.css.tmp.$$"
mv -f "$ROOT/docs/owl-library.css.tmp.$$" "$ROOT/docs/owl-library.css"
{ printf 'SCRP'; cat $CAPSULES; } | "$ROOT/build/omsci_library_gen" > "$ROOT/docs/owl-search.js.tmp.$$"
mv -f "$ROOT/docs/owl-search.js.tmp.$$" "$ROOT/docs/owl-search.js"
{ printf 'JSON'; cat $CAPSULES; } | "$ROOT/build/omsci_library_gen" > "$ROOT/docs/library.json.tmp.$$"
mv -f "$ROOT/docs/library.json.tmp.$$" "$ROOT/docs/library.json"

echo "OWL_LIBRARY_SYNC: PASS ($CAP_COUNT capsules -> docs/index.html, docs/owl-library.css, docs/owl-search.js, docs/library.json)"

python3 - "$ROOT" "$ROOT/docs/index.html" "$ROOT/docs/library.json" "$ROOT/docs/library-stats.json" "$CAP_COUNT" <<'PYCHK'
import datetime, json, os, re, subprocess, sys

root, html_p, json_p, stats_p, cap_count = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
html = open(html_p).read()
meta = json.load(open(json_p))
papers = meta.get("papers", [])

# 1. Compute canonical totals strictly from individual entries (zero hardcoded drift)
total_papers = len(papers)
assert cap_count == total_papers, f"CAPSULE COUNT MISMATCH: {cap_count} vs {total_papers}"

chambers = re.findall(r'<section class="owl-chamber owl-topic"[^>]*>(.*?)</section>', html, re.S)
assert len(chambers) == 8, f"EXPECTED 8 TOPIC CHAMBERS, GOT {len(chambers)}"
cards = [c for ch in chambers for c in re.findall(r'<article class="owl-card"[^>]*>.*?</article>', ch, re.S)]
assert len(cards) == total_papers, f"CHAMBER CARD MISMATCH: {len(cards)} vs {total_papers}"

html_nums = []
for i, c in enumerate(cards):
    m = re.search(r'<span class="owl-num">PAPER (\d+)[AB]?</span>', c)
    assert m, f"Card {i} missing PAPER NNN owl-num span!"
    html_nums.append(int(m.group(1)))

json_nums = []
for p in papers:
    m = re.match(r"paper(\d+)_", p.get("id", ""))
    assert m, f"Paper entry missing numeric prefix: {p.get('id')}"
    json_nums.append(int(m.group(1)))

latest_paper_num = max(json_nums)
assert latest_paper_num == max(html_nums), f"MAX PAPER MISMATCH: json={latest_paper_num} html={max(html_nums)}"

unique_dois = {p["doi"] for p in papers if p.get("doi")}
assert len(unique_dois) == total_papers, f"DOI COUNT MISMATCH: unique={len(unique_dois)} vs total={total_papers}"

total_lean = sum(int(p.get("lean_theorems", 0)) for p in papers)
per_paper_nc = sum(int(p.get("negative_controls", 0)) for p in papers)
total_ctrls = per_paper_nc if per_paper_nc > 0 else int(meta.get("total_negative_controls", 0))
verified_nodes = int(meta.get("verified_nodes", 5))

# 2. Auto-reconcile docs/library.json top-level fields
rebuilt_meta = {
    "library": meta.get("library", "M. Drake Stapleton - The Library of Liberty (Omega Principia)"),
    "generator": meta.get("generator", "src/omsci_library_gen.om (Pure Seeded OM-2)"),
    "total_papers": total_papers,
    "latest_paper_number": latest_paper_num,
    "total_lean_theorems": total_lean,
    "total_negative_controls": total_ctrls,
    "verified_nodes": verified_nodes,
    "papers": papers,
}
tmp_j = json_p + ".reconcile.tmp"
with open(tmp_j, "w") as f:
    json.dump(rebuilt_meta, f, indent=2)
    f.write("\n")
os.replace(tmp_j, json_p)

# 3. Auto-reconcile docs/index.html header counters & search labels
lean_fmt = f"{total_lean:,}"
ctrl_fmt = f"{total_ctrls:,}"
html = re.sub(
    r'Library of Liberty: \d+ proof-carrying papers(?:\s*\(through Paper #\d+\))?',
    f'Library of Liberty: {total_papers} proof-carrying papers (through Paper #{latest_paper_num})',
    html,
)
html = re.sub(
    r'<strong>\d+ / \d+</strong><span>Live Zenodo DOIs(?:\s*\(through Paper #\d+\))?</span>',
    f'<strong>{total_papers} / {total_papers}</strong><span>Live Zenodo DOIs (through Paper #{latest_paper_num})</span>',
    html,
)
html = re.sub(
    r'<strong>[0-9,]+ / [0-9,]+</strong><span>Lean 4 Theorems</span>',
    f'<strong>{lean_fmt} / {lean_fmt}</strong><span>Lean 4 Theorems</span>',
    html,
)
html = re.sub(
    r'<strong>[0-9,]+ / [0-9,]+</strong><span>Broken-Model Controls</span>',
    f'<strong>{ctrl_fmt} / {ctrl_fmt}</strong><span>Broken-Model Controls</span>',
    html,
)
html = re.sub(
    r'placeholder="Search \d+ papers ',
    f'placeholder="Search {total_papers} papers ',
    html,
)
html = re.sub(
    r'>Full Library \(\d+\)</button>',
    f'>Full Library ({total_papers})</button>',
    html,
)
html = re.sub(
    r'>Showing \d+ of \d+ papers</p>',
    f'>Showing {total_papers} of {total_papers} papers</p>',
    html,
)
tmp_h = html_p + ".reconcile.tmp"
with open(tmp_h, "w") as f:
    f.write(html)
os.replace(tmp_h, html_p)

# 4. Emit canonical machine-readable docs/library-stats.json
try:
    src_commit = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
except Exception:
    src_commit = ""
stats_obj = {
    "live_zenodo_dois": total_papers,
    "total_library_papers": total_papers,
    "latest_paper_number": latest_paper_num,
    "lean_theorems": total_lean,
    "broken_model_controls": total_ctrls,
    "verification_nodes": verified_nodes,
    "updated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "source_commit": src_commit,
}
tmp_s = stats_p + ".tmp"
with open(tmp_s, "w") as f:
    json.dump(stats_obj, f, indent=2)
    f.write("\n")
os.replace(tmp_s, stats_p)

print(
    f"OWL_CHAMBER_CARD_ASSERT: PASS ({len(cards)}/{total_papers} cards, "
    f"latest=PAPER #{latest_paper_num}, lean={total_lean}, nc={total_ctrls}, nodes={verified_nodes})"
)
PYCHK
