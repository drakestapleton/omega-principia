#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate.sh -- End-to-end cross-platform verification gate for OMSC01 (macOS ARM64 & Linux AArch64)
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
if [ "${1:-}" = "--strand" ]; then exec sh "$ROOT/verify_node.sh" --strand; fi
if [ "${1:-}" = "--om4d02" ]; then exec sh "$ROOT/verify_node.sh" --om4d02; fi
if [ "${1:-}" = "--artisan-probes" ]; then exec sh "$ROOT/verify_node.sh" "$@"; fi
if [ "${1:-}" = "--sort-intervals" ]; then exec sh "$ROOT/verify_node.sh" "$@"; fi
if [ "${1:-}" = "--batch-schedules" ]; then exec sh "$ROOT/verify_node.sh" "$@"; fi
if [ "${1:-}" = "--replay-requests" ]; then exec sh "$ROOT/verify_node.sh" "$@"; fi
case "${1:-}" in
  --ym-link|--ym-windows|--ym-windings) exec sh "$ROOT/verify_node.sh" "$@" ;;
esac
if [ "${1:-}" = "--reflection" ]; then exec sh "$ROOT/verify_node.sh" "$@"; fi
case "${1:-}" in --router-replay|--channel-retention) exec sh "$ROOT/verify_node.sh" "$@" ;; esac
sh "$ROOT/verify_node.sh" --yang-series
if [ "${1:-}" = "--yang-series" ]; then exit 0; fi
sh "$ROOT/verify_node.sh" --om4d02
sh "$ROOT/verify_node.sh" --strand
sh "$ROOT/verify_node.sh" --reflection
sh "$ROOT/verify_node.sh" --artisan-probes
sh "$ROOT/verify_node.sh" --sort-intervals
sh "$ROOT/verify_node.sh" --batch-schedules
sh "$ROOT/verify_node.sh" --replay-requests
sh "$ROOT/verify_node.sh" --router-replay
sh "$ROOT/verify_node.sh" --channel-retention
OS="$(uname -s)"
ARCH="$(uname -m)"
mkdir -p "$ROOT/build" "$ROOT/paper"

compile_om() {
  src="$1"
  out="$2"
  if [ "$OS" = "Darwin" ]; then
    OMC="${OMC:-$HOME/.local/bin/omc}"
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1
  elif [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; then
    OMC="${OMC:-$(command -v omc || echo "$HOME/.local/bin/omc")}"
    { printf 'target x86linux\n'; cat "$src"; } | "$OMC" > "$out"
    chmod +x "$out"
  else
    OMC="${OMC:-$HOME/canon/omega-mv/seed/out/omc}"
    "$OMC" < "$src" > "$out"
    chmod +x "$out"
  fi
}

echo "[1/6] Compiling pure seeded OM-2 binaries (zero C, zero Python)..."
compile_om "$ROOT/src/omsci_core.om"             "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_publish.om"          "$ROOT/build/omsci_publish"
compile_om "$ROOT/src/omsci_zenodo.om"           "$ROOT/build/omsci_zenodo"
compile_om "$ROOT/src/omsci_paper_lint.om"       "$ROOT/build/omsci_paper_lint"
compile_om "$ROOT/src/omsci_alphaxiv.om"         "$ROOT/build/omsci_alphaxiv"
compile_om "$ROOT/src/omsci_vpvnp_audit.om"      "$ROOT/build/omsci_vpvnp_audit"
compile_om "$ROOT/src/omsci_vpvnp_publish.om"    "$ROOT/build/omsci_vpvnp_publish"
compile_om "$ROOT/src/omsci_collider.om"         "$ROOT/build/omsci_collider"
compile_om "$ROOT/src/omsci_collider_publish.om" "$ROOT/build/omsci_collider_publish"
compile_om "$ROOT/src/omsci_pnp_m7.om"           "$ROOT/build/omsci_pnp_m7"
compile_om "$ROOT/src/omsci_pnp_publish.om"      "$ROOT/build/omsci_pnp_publish"
compile_om "$ROOT/src/omsci_pnp_m8.om"           "$ROOT/build/omsci_pnp_m8"
compile_om "$ROOT/src/omsci_pnp_m8_publish.om"   "$ROOT/build/omsci_pnp_m8_publish"
compile_om "$ROOT/src/omsci_principia.om"        "$ROOT/build/omsci_principia"
compile_om "$ROOT/src/omsci_principia_publish.om" "$ROOT/build/omsci_principia_publish"
compile_om "$ROOT/src/omsci_continuations.om"    "$ROOT/build/omsci_continuations"
compile_om "$ROOT/src/omsci_continuations_publish.om" "$ROOT/build/omsci_continuations_publish"
compile_om "$ROOT/src/omsci_edge_tls.om"         "$ROOT/build/omsci_edge_tls"
compile_om "$ROOT/src/omsci_edge_tls_publish.om" "$ROOT/build/omsci_edge_tls_publish"
compile_om "$ROOT/src/omsci_vfio_gb10.om"        "$ROOT/build/omsci_vfio_gb10"
compile_om "$ROOT/src/omsci_vfio_gb10_publish.om" "$ROOT/build/omsci_vfio_gb10_publish"
compile_om "$ROOT/src/omsci_droids_om2.om"       "$ROOT/build/omsci_droids_om2"
compile_om "$ROOT/src/omsci_droids_om2_publish.om" "$ROOT/build/omsci_droids_om2_publish"
compile_om "$ROOT/src/omsci_clockfree_ctrl.om"   "$ROOT/build/omsci_clockfree_ctrl"
compile_om "$ROOT/src/omsci_clockfree_pipe_test.om" "$ROOT/build/omsci_clockfree_pipe_test"
compile_om "$ROOT/src/omsci_wave_particle_loop.om" "$ROOT/build/omsci_wave_particle_loop"
compile_om "$ROOT/src/omsci_wave_particle_loop_publish.om" "$ROOT/build/omsci_wave_particle_loop_publish"
compile_om "$ROOT/src/omsci_bell_compression.om" "$ROOT/build/omsci_bell_compression"
compile_om "$ROOT/src/omsci_bell_collider.om"    "$ROOT/build/omsci_bell_collider"
compile_om "$ROOT/src/omsci_bell_collider_publish.om" "$ROOT/build/omsci_bell_collider_publish"
compile_om "$ROOT/src/omsci_clockfree_layers.om" "$ROOT/build/omsci_clockfree_layers"
compile_om "$ROOT/src/omsci_clockfree_layers_publish.om" "$ROOT/build/omsci_clockfree_layers_publish"
compile_om "$ROOT/src/omega_trace.om"            "$ROOT/build/omega_trace"
compile_om "$ROOT/src/omsci_omega_trace_publish.om" "$ROOT/build/omsci_omega_trace_publish"
compile_om "$ROOT/src/omsci_poset_collider.om"   "$ROOT/build/omsci_poset_collider"
compile_om "$ROOT/src/omsci_poset_collider_publish.om" "$ROOT/build/omsci_poset_collider_publish"
compile_om "$ROOT/src/omega_pnp.om"              "$ROOT/build/omega_pnp"
compile_om "$ROOT/src/omsci_omega_pnp_publish.om" "$ROOT/build/omsci_omega_pnp_publish"
compile_om "$ROOT/src/omsci_photon_collider.om"  "$ROOT/build/omsci_photon_collider"
compile_om "$ROOT/src/omsci_photon_collider_publish.om" "$ROOT/build/omsci_photon_collider_publish"
compile_om "$ROOT/src/omsci_lightcone_entropy.om" "$ROOT/build/omsci_lightcone_entropy"
compile_om "$ROOT/src/omsci_lightcone_entropy_publish.om" "$ROOT/build/omsci_lightcone_entropy_publish"
compile_om "$ROOT/src/omega_lhc.om" "$ROOT/build/omega_lhc"
compile_om "$ROOT/src/omsci_lhc_collider_publish.om" "$ROOT/build/omsci_lhc_collider_publish"
compile_om "$ROOT/src/omsci_failure_collider.om" "$ROOT/build/omsci_failure_collider"
compile_om "$ROOT/src/omsci_failure_collider_publish.om" "$ROOT/build/omsci_failure_collider_publish"
compile_om "$ROOT/src/omsci_quantum_sorting.om" "$ROOT/build/omsci_quantum_sorting"
compile_om "$ROOT/src/omsci_quantum_sorting_publish.om" "$ROOT/build/omsci_quantum_sorting_publish"
compile_om "$ROOT/src/omsci_qcircuit_lookahead.om" "$ROOT/build/omsci_qcircuit_lookahead"
compile_om "$ROOT/src/omsci_qcircuit_lookahead_publish.om" "$ROOT/build/omsci_qcircuit_lookahead_publish"
compile_om "$ROOT/src/omsci_horizon_idastar.om" "$ROOT/build/omsci_horizon_idastar"
compile_om "$ROOT/src/omsci_horizon_idastar_publish.om" "$ROOT/build/omsci_horizon_idastar_publish"
compile_om "$ROOT/src/omsci_gb10_vfio_collider.om" "$ROOT/build/omsci_gb10_vfio_collider"
compile_om "$ROOT/src/omsci_gb10_vfio_collider_publish.om" "$ROOT/build/omsci_gb10_vfio_collider_publish"
compile_om "$ROOT/src/omsci_cern_open_discovery.om" "$ROOT/build/omsci_cern_open_discovery"
compile_om "$ROOT/src/omsci_cern_open_discovery_publish.om" "$ROOT/build/omsci_cern_open_discovery_publish"
compile_om "$ROOT/src/omsci_dfs_hybrid_frontier.om" "$ROOT/build/omsci_dfs_hybrid_frontier"
compile_om "$ROOT/src/omsci_dfs_hybrid_frontier_publish.om" "$ROOT/build/omsci_dfs_hybrid_frontier_publish"
compile_om "$ROOT/src/omsci_swap_fiber_asymptotic.om" "$ROOT/build/omsci_swap_fiber_asymptotic"
compile_om "$ROOT/src/omsci_swap_fiber_asymptotic_publish.om" "$ROOT/build/omsci_swap_fiber_asymptotic_publish"
compile_om "$ROOT/src/omsci_sp_t3_quantum_sorting.om" "$ROOT/build/omsci_sp_t3_quantum_sorting"
compile_om "$ROOT/src/omsci_sp_t3_quantum_sorting_publish.om" "$ROOT/build/omsci_sp_t3_quantum_sorting_publish"
compile_om "$ROOT/src/omsci_clockfree_lfp_hc.om" "$ROOT/build/omsci_clockfree_lfp_hc"
compile_om "$ROOT/src/omsci_clockfree_lfp_hc_publish.om" "$ROOT/build/omsci_clockfree_lfp_hc_publish"
compile_om "$ROOT/src/omsci_subtour_lfp.om" "$ROOT/build/omsci_subtour_lfp"
compile_om "$ROOT/src/omsci_subtour_lfp_publish.om" "$ROOT/build/omsci_subtour_lfp_publish"
compile_om "$ROOT/src/omsci_millennium_collider.om" "$ROOT/build/omsci_millennium_collider"
compile_om "$ROOT/src/omsci_millennium_collider_publish.om" "$ROOT/build/omsci_millennium_collider_publish"
compile_om "$ROOT/src/omsci_bsd_collider.om" "$ROOT/build/omsci_bsd_collider"
compile_om "$ROOT/src/omsci_bsd_collider_publish.om" "$ROOT/build/omsci_bsd_collider_publish"
compile_om "$ROOT/src/omsci_ultrametric_bipartite.om" "$ROOT/build/omsci_ultrametric_bipartite"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  compile_om "$ROOT/src/omsci_ultrametric_bipartite_sm121_gemm.om" "$ROOT/build/omsci_ultrametric_bipartite_sm121_gemm"
  compile_om "$ROOT/src/omsci_open_kissing_sm121_gemm.om" "$ROOT/build/omsci_open_kissing_sm121_gemm"
  compile_om "$ROOT/src/omsci_mcsp_witt_ghost_sm121_gemm.om" "$ROOT/build/omsci_mcsp_witt_ghost_sm121_gemm"
  compile_om "$ROOT/src/omsci_matmul4x4_sm121_gemm.om" "$ROOT/build/omsci_matmul4x4_sm121_gemm"
  compile_om "$ROOT/src/omsci_su2_wilson_rg_sm121_gemm.om" "$ROOT/build/omsci_su2_wilson_rg_sm121_gemm"
  compile_om "$ROOT/src/omsci_navier_stokes_biot_savart_sm121_gemm.om" "$ROOT/build/omsci_navier_stokes_biot_savart_sm121_gemm"
  compile_om "$ROOT/src/omsci_asymmetric_bipartite_sm121_gemm.om" "$ROOT/build/omsci_asymmetric_bipartite_sm121_gemm"
  compile_om "$ROOT/src/omsci_ramsey_circulant_sm121_gemm.om" "$ROOT/build/omsci_ramsey_circulant_sm121_gemm"
  compile_om "$ROOT/src/omsci_golomb_sidon_sm121_gemm.om" "$ROOT/build/omsci_golomb_sidon_sm121_gemm"
  compile_om "$ROOT/src/omsci_hadamard_williamson_sm121_gemm.om" "$ROOT/build/omsci_hadamard_williamson_sm121_gemm"
  compile_om "$ROOT/src/omsci_vdw_schur_sm121_gemm.om" "$ROOT/build/omsci_vdw_schur_sm121_gemm"
  compile_om "$ROOT/src/omsci_collatz_2adic_sm121_gemm.om" "$ROOT/build/omsci_collatz_2adic_sm121_gemm"
  compile_om "$ROOT/src/omsci_pell_cf_sm121_gemm.om" "$ROOT/build/omsci_pell_cf_sm121_gemm"
  compile_om "$ROOT/src/omsci_mertens_chebyshev_sm121_gemm.om" "$ROOT/build/omsci_mertens_chebyshev_sm121_gemm"
  compile_om "$ROOT/src/omsci_waring_sums_sm121_gemm.om" "$ROOT/build/omsci_waring_sums_sm121_gemm"
  compile_om "$ROOT/src/omsci_partition_ramanujan_sm121_gemm.om" "$ROOT/build/omsci_partition_ramanujan_sm121_gemm"
fi
compile_om "$ROOT/src/omsci_ultrametric_bipartite_publish.om" "$ROOT/build/omsci_ultrametric_bipartite_publish"
compile_om "$ROOT/src/omsci_open_kissing_collider.om" "$ROOT/build/omsci_open_kissing_collider"
compile_om "$ROOT/src/omsci_open_kissing_publish.om" "$ROOT/build/omsci_open_kissing_publish"
compile_om "$ROOT/src/omsci_bsd_cassels_tate_4selmer.om" "$ROOT/build/omsci_bsd_cassels_tate_4selmer"
compile_om "$ROOT/src/omsci_bsd_cassels_tate_4selmer_publish.om" "$ROOT/build/omsci_bsd_cassels_tate_4selmer_publish"
compile_om "$ROOT/src/omsci_mcsp_witt_ghost.om" "$ROOT/build/omsci_mcsp_witt_ghost"
compile_om "$ROOT/src/omsci_mcsp_witt_ghost_publish.om" "$ROOT/build/omsci_mcsp_witt_ghost_publish"
compile_om "$ROOT/src/omsci_matmul4x4_hensel.om" "$ROOT/build/omsci_matmul4x4_hensel"
compile_om "$ROOT/src/omsci_matmul4x4_hensel_publish.om" "$ROOT/build/omsci_matmul4x4_hensel_publish"
compile_om "$ROOT/src/omsci_su2_wilson_rg_tomography.om" "$ROOT/build/omsci_su2_wilson_rg_tomography"
compile_om "$ROOT/src/omsci_su2_wilson_rg_publish.om" "$ROOT/build/omsci_su2_wilson_rg_publish"
compile_om "$ROOT/src/omsci_bsd_noncm_murmuration_harmonics.om" "$ROOT/build/omsci_bsd_noncm_murmuration_harmonics"
compile_om "$ROOT/src/omsci_bsd_noncm_murmuration_harmonics_publish.om" "$ROOT/build/omsci_bsd_noncm_murmuration_harmonics_publish"
compile_om "$ROOT/src/omsci_navier_stokes_biot_savart.om" "$ROOT/build/omsci_navier_stokes_biot_savart"
compile_om "$ROOT/src/omsci_navier_stokes_biot_savart_publish.om" "$ROOT/build/omsci_navier_stokes_biot_savart_publish"
compile_om "$ROOT/src/omsci_asymmetric_bipartite_witt.om" "$ROOT/build/omsci_asymmetric_bipartite_witt"
compile_om "$ROOT/src/omsci_asymmetric_bipartite_publish.om" "$ROOT/build/omsci_asymmetric_bipartite_publish"
compile_om "$ROOT/src/omsci_ramsey_circulant_paley.om" "$ROOT/build/omsci_ramsey_circulant_paley"
compile_om "$ROOT/src/omsci_ramsey_circulant_publish.om" "$ROOT/build/omsci_ramsey_circulant_publish"
compile_om "$ROOT/src/omsci_bsd_cubic_twist_3selmer.om" "$ROOT/build/omsci_bsd_cubic_twist_3selmer"
compile_om "$ROOT/src/omsci_bsd_cubic_twist_3selmer_publish.om" "$ROOT/build/omsci_bsd_cubic_twist_3selmer_publish"
compile_om "$ROOT/src/omsci_golomb_sidon_ruler.om" "$ROOT/build/omsci_golomb_sidon_ruler"
compile_om "$ROOT/src/omsci_golomb_sidon_publish.om" "$ROOT/build/omsci_golomb_sidon_publish"
compile_om "$ROOT/src/omsci_hadamard_williamson.om" "$ROOT/build/omsci_hadamard_williamson"
compile_om "$ROOT/src/omsci_hadamard_williamson_publish.om" "$ROOT/build/omsci_hadamard_williamson_publish"
compile_om "$ROOT/src/omsci_vdw_schur_collider.om" "$ROOT/build/omsci_vdw_schur_collider"
compile_om "$ROOT/src/omsci_vdw_schur_publish.om" "$ROOT/build/omsci_vdw_schur_publish"
compile_om "$ROOT/src/omsci_collatz_2adic_cycle.om" "$ROOT/build/omsci_collatz_2adic_cycle"
compile_om "$ROOT/src/omsci_collatz_2adic_publish.om" "$ROOT/build/omsci_collatz_2adic_publish"
compile_om "$ROOT/src/omsci_abc_frey_szpiro_bsd_collider.om" "$ROOT/build/omsci_abc_frey_szpiro_bsd_collider"
compile_om "$ROOT/src/omsci_abc_frey_szpiro_bsd_collider_publish.om" "$ROOT/build/omsci_abc_frey_szpiro_bsd_collider_publish"
compile_om "$ROOT/src/omsci_pell_cf_class_number.om" "$ROOT/build/omsci_pell_cf_class_number"
compile_om "$ROOT/src/omsci_pell_cf_publish.om" "$ROOT/build/omsci_pell_cf_publish"
compile_om "$ROOT/src/omsci_mertens_chebyshev_prime.om" "$ROOT/build/omsci_mertens_chebyshev_prime"
compile_om "$ROOT/src/omsci_mertens_chebyshev_publish.om" "$ROOT/build/omsci_mertens_chebyshev_publish"
compile_om "$ROOT/src/omsci_waring_sums_of_powers.om" "$ROOT/build/omsci_waring_sums_of_powers"
compile_om "$ROOT/src/omsci_waring_sums_publish.om" "$ROOT/build/omsci_waring_sums_publish"
compile_om "$ROOT/src/omsci_partition_ramanujan.om" "$ROOT/build/omsci_partition_ramanujan"
compile_om "$ROOT/src/omsci_partition_ramanujan_publish.om" "$ROOT/build/omsci_partition_ramanujan_publish"
compile_om "$ROOT/src/omsci_bsd_rank4_higher_derivatives.om" "$ROOT/build/omsci_bsd_rank4_higher_derivatives"
compile_om "$ROOT/src/omsci_bsd_rank4_higher_derivatives_publish.om" "$ROOT/build/omsci_bsd_rank4_higher_derivatives_publish"
compile_om "$ROOT/src/omsci_discrete_quantum_tur_collider.om" "$ROOT/build/omsci_discrete_quantum_tur_collider"
compile_om "$ROOT/src/omsci_discrete_quantum_tur_collider_publish.om" "$ROOT/build/omsci_discrete_quantum_tur_collider_publish"
compile_om "$ROOT/src/omsci_omega_million_uring.om" "$ROOT/build/omsci_omega_million_uring"
compile_om "$ROOT/src/omsci_omega_million_uring_publish.om" "$ROOT/build/omsci_omega_million_uring_publish"
compile_om "$ROOT/src/omsci_matmul_universal_lb.om" "$ROOT/build/omsci_matmul_universal_lb"
compile_om "$ROOT/src/omsci_matmul_universal_lb_witness.om" "$ROOT/build/omsci_matmul_universal_lb_witness"
compile_om "$ROOT/src/omsci_matmul_universal_lb_publish.om" "$ROOT/build/omsci_matmul_universal_lb_publish"
compile_om "$ROOT/src/omsci_hec_n6_seven_new_facet_orbits.om" "$ROOT/build/omsci_hec_n6_seven_new_facet_orbits"
compile_om "$ROOT/src/omsci_hec6_ridge_hunter.om" "$ROOT/build/omsci_hec6_ridge_hunter"
compile_om "$ROOT/src/omsci_hec_contraction_prover.om" "$ROOT/build/omsci_hec_contraction_prover"
compile_om "$ROOT/src/omsci_hec_n6_seven_new_facet_orbits_publish.om" "$ROOT/build/omsci_hec_n6_seven_new_facet_orbits_publish"
compile_om "$ROOT/src/omsci_qec_stabilizer_world_records.om" "$ROOT/build/omsci_qec_stabilizer_world_records"
compile_om "$ROOT/src/omsci_qec_expurgate.om" "$ROOT/build/omsci_qec_expurgate"
compile_om "$ROOT/src/omsci_qec_expurgate_hc.om" "$ROOT/build/omsci_qec_expurgate_hc"
compile_om "$ROOT/src/omsci_qec_expurgate_d5_256.om" "$ROOT/build/omsci_qec_expurgate_d5_256"
compile_om "$ROOT/src/omsci_qec_stabilizer_world_records_publish.om" "$ROOT/build/omsci_qec_stabilizer_world_records_publish"
compile_om "$ROOT/src/omsci_matmul_dyadic_world_records.om" "$ROOT/build/omsci_matmul_dyadic_world_records"
compile_om "$ROOT/src/omsci_matmul_oblique_v4.om" "$ROOT/build/omsci_matmul_oblique_v4"
compile_om "$ROOT/src/omsci_matmul_dyadic_world_records_publish.om" "$ROOT/build/omsci_matmul_dyadic_world_records_publish"
compile_om "$ROOT/src/omsci_vpvnp_collider.om" "$ROOT/build/omsci_vpvnp_collider"
compile_om "$ROOT/src/omsci_vpvnp_1pflop_collider_publish.om" "$ROOT/build/omsci_vpvnp_1pflop_collider_publish"
compile_om "$ROOT/src/omsci_vpvnp_frontier_ext.om" "$ROOT/build/omsci_vpvnp_frontier_ext"
compile_om "$ROOT/src/omsci_vpvnp_frontier_extensions_publish.om" "$ROOT/build/omsci_vpvnp_frontier_extensions_publish"
compile_om "$ROOT/src/omsci_hec_n7_nine_new_facet_orbits.om" "$ROOT/build/omsci_hec_n7_nine_new_facet_orbits"
compile_om "$ROOT/src/omsci_hec7_ridge_hunter.om" "$ROOT/build/omsci_hec7_ridge_hunter"
compile_om "$ROOT/src/omsci_hec_n7_nine_new_facet_orbits_publish.om" "$ROOT/build/omsci_hec_n7_nine_new_facet_orbits_publish"
compile_om "$ROOT/src/omsci_substrate_intelligence_empirical.om" "$ROOT/build/omsci_substrate_intelligence_empirical"
compile_om "$ROOT/src/omsci_substrate_intelligence_empirical_publish.om" "$ROOT/build/omsci_substrate_intelligence_empirical_publish"
compile_om "$ROOT/src/omsci_vpvnp_borda_hilbert.om" "$ROOT/build/omsci_vpvnp_borda_hilbert"
compile_om "$ROOT/src/omsci_vpvnp_borda_hilbert_publish.om" "$ROOT/build/omsci_vpvnp_borda_hilbert_publish"
compile_om "$ROOT/src/omsci_andw_nine_cwc_world_records.om" "$ROOT/build/omsci_andw_nine_cwc_world_records"
compile_om "$ROOT/src/omsci_andw_nine_cwc_world_records_publish.om" "$ROOT/build/omsci_andw_nine_cwc_world_records_publish"
compile_om "$ROOT/src/omsci_ips_boolean_bridge.om" "$ROOT/build/omsci_ips_boolean_bridge"
compile_om "$ROOT/src/omsci_ips_boolean_bridge_publish.om" "$ROOT/build/omsci_ips_boolean_bridge_publish"
compile_om "$ROOT/src/omsci_neural_timeless_decoder.om" "$ROOT/build/omsci_neural_timeless_decoder"
compile_om "$ROOT/src/omsci_neural_timeless_decoder_publish.om" "$ROOT/build/omsci_neural_timeless_decoder_publish"
compile_om "$ROOT/src/omsci_valiant_rigidity.om" "$ROOT/build/omsci_valiant_rigidity"
compile_om "$ROOT/src/omsci_valiant_rigidity_publish.om" "$ROOT/build/omsci_valiant_rigidity_publish"
compile_om "$ROOT/src/omsci_cat0_mat_contraction.om" "$ROOT/build/omsci_cat0_mat_contraction"
compile_om "$ROOT/src/omsci_cat0_mat_contraction_publish.om" "$ROOT/build/omsci_cat0_mat_contraction_publish"
compile_om "$ROOT/src/omsci_riemann_jensen_dbn.om" "$ROOT/build/omsci_riemann_jensen_dbn"
compile_om "$ROOT/src/omsci_riemann_jensen_dbn_publish.om" "$ROOT/build/omsci_riemann_jensen_dbn_publish"
compile_om "$ROOT/src/omsci_smolensky_williams.om" "$ROOT/build/omsci_smolensky_williams"
compile_om "$ROOT/src/omsci_smolensky_williams_publish.om" "$ROOT/build/omsci_smolensky_williams_publish"
compile_om "$ROOT/src/omsci_yang_mills_canyon.om" "$ROOT/build/omsci_yang_mills_canyon"
compile_om "$ROOT/src/omsci_yang_mills_canyon_publish.om" "$ROOT/build/omsci_yang_mills_canyon_publish"
compile_om "$ROOT/src/omsci_hec_n8_five_new_facet_orbits.om" "$ROOT/build/omsci_hec_n8_five_new_facet_orbits"
compile_om "$ROOT/src/omsci_hec_n8_five_new_facet_orbits_publish.om" "$ROOT/build/omsci_hec_n8_five_new_facet_orbits_publish"
compile_om "$ROOT/src/omsci_flag_k7_matrix_lifting.om" "$ROOT/build/omsci_flag_k7_matrix_lifting"
compile_om "$ROOT/src/omsci_flag_k7_matrix_lifting_publish.om" "$ROOT/build/omsci_flag_k7_matrix_lifting_publish"
compile_om "$ROOT/src/omsci_navier_stokes_dyadic_bkm.om" "$ROOT/build/omsci_navier_stokes_dyadic_bkm"
compile_om "$ROOT/src/omsci_navier_stokes_dyadic_bkm_publish.om" "$ROOT/build/omsci_navier_stokes_dyadic_bkm_publish"
compile_om "$ROOT/src/omsci_yang_mills_su3.om" "$ROOT/build/omsci_yang_mills_su3"
compile_om "$ROOT/src/omsci_yang_mills_su3_publish.om" "$ROOT/build/omsci_yang_mills_su3_publish"
compile_om "$ROOT/src/omsci_gct_kronecker_spd.om" "$ROOT/build/omsci_gct_kronecker_spd"
compile_om "$ROOT/src/omsci_gct_kronecker_spd_publish.om" "$ROOT/build/omsci_gct_kronecker_spd_publish"
compile_om "$ROOT/src/omsci_bsd_higher_rank.om" "$ROOT/build/omsci_bsd_higher_rank"
compile_om "$ROOT/src/omsci_bsd_higher_rank_publish.om" "$ROOT/build/omsci_bsd_higher_rank_publish"
compile_om "$ROOT/src/omsci_yang_mills_rg_transfer.om" "$ROOT/build/omsci_yang_mills_rg_transfer"
compile_om "$ROOT/src/omsci_yang_mills_rg_transfer_publish.om" "$ROOT/build/omsci_yang_mills_rg_transfer_publish"
compile_om "$ROOT/src/omsci_monotone_kw_razborov_tardos.om" "$ROOT/build/omsci_monotone_kw_razborov_tardos"
compile_om "$ROOT/src/omsci_monotone_kw_razborov_tardos_publish.om" "$ROOT/build/omsci_monotone_kw_razborov_tardos_publish"
compile_om "$ROOT/src/omsci_autocorr_sidon_sdp.om" "$ROOT/build/omsci_autocorr_sidon_sdp"
compile_om "$ROOT/src/omsci_autocorr_sidon_sdp_publish.om" "$ROOT/build/omsci_autocorr_sidon_sdp_publish"
compile_om "$ROOT/src/omsci_hodge_algebraic_cycles.om" "$ROOT/build/omsci_hodge_algebraic_cycles"
compile_om "$ROOT/src/omsci_hodge_algebraic_cycles_publish.om" "$ROOT/build/omsci_hodge_algebraic_cycles_publish"
compile_om "$ROOT/src/omsci_yang_mills_uv_af.om" "$ROOT/build/omsci_yang_mills_uv_af"
compile_om "$ROOT/src/omsci_yang_mills_uv_af_publish.om" "$ROOT/build/omsci_yang_mills_uv_af_publish"
compile_om "$ROOT/src/omsci_pvsnp_algebrization_mcsp.om" "$ROOT/build/omsci_pvsnp_algebrization_mcsp"
compile_om "$ROOT/src/omsci_pvsnp_algebrization_mcsp_publish.om" "$ROOT/build/omsci_pvsnp_algebrization_mcsp_publish"
compile_om "$ROOT/src/omsci_abc_szpiro_ramanujan.om" "$ROOT/build/omsci_abc_szpiro_ramanujan"
compile_om "$ROOT/src/omsci_abc_szpiro_ramanujan_publish.om" "$ROOT/build/omsci_abc_szpiro_ramanujan_publish"
compile_om "$ROOT/src/omsci_pvsnp_proof_complexity_tfnp.om" "$ROOT/build/omsci_pvsnp_proof_complexity_tfnp"
compile_om "$ROOT/src/omsci_pvsnp_proof_complexity_tfnp_publish.om" "$ROOT/build/omsci_pvsnp_proof_complexity_tfnp_publish"
compile_om "$ROOT/src/omsci_collatz_syracuse_steiner.om" "$ROOT/build/omsci_collatz_syracuse_steiner"
compile_om "$ROOT/src/omsci_collatz_syracuse_steiner_publish.om" "$ROOT/build/omsci_collatz_syracuse_steiner_publish"
compile_om "$ROOT/src/omsci_yang_mills_bpst.om" "$ROOT/build/omsci_yang_mills_bpst"
compile_om "$ROOT/src/omsci_yang_mills_bpst_publish.om" "$ROOT/build/omsci_yang_mills_bpst_publish"
compile_om "$ROOT/src/omsci_matmul_tensor_rank_lb.om" "$ROOT/build/omsci_matmul_tensor_rank_lb"
compile_om "$ROOT/src/omsci_matmul_tensor_rank_lb_publish.om" "$ROOT/build/omsci_matmul_tensor_rank_lb_publish"
compile_om "$ROOT/src/omsci_yang_mills_closed_surface.om" "$ROOT/build/omsci_yang_mills_closed_surface"
compile_om "$ROOT/src/omsci_yang_mills_closed_surface_publish.om" "$ROOT/build/omsci_yang_mills_closed_surface_publish"
compile_om "$ROOT/src/omsci_riemann_jensen_d456.om" "$ROOT/build/omsci_riemann_jensen_d456"
compile_om "$ROOT/src/omsci_riemann_jensen_d456_publish.om" "$ROOT/build/omsci_riemann_jensen_d456_publish"
compile_om "$ROOT/src/omsci_yang_mills_su3_closed_surface.om" "$ROOT/build/omsci_yang_mills_su3_closed_surface"
compile_om "$ROOT/src/omsci_yang_mills_su3_closed_surface_publish.om" "$ROOT/build/omsci_yang_mills_su3_closed_surface_publish"
compile_om "$ROOT/src/omsci_ns_high_shell.om" "$ROOT/build/omsci_ns_high_shell"
compile_om "$ROOT/src/omsci_ns_high_shell_publish.om" "$ROOT/build/omsci_ns_high_shell_publish"
compile_om "$ROOT/src/omsci_bmc_exact_cert.om" "$ROOT/build/omsci_bmc_exact_cert"
compile_om "$ROOT/src/omsci_bmc_exact_cert_publish.om" "$ROOT/build/omsci_bmc_exact_cert_publish"
compile_om "$ROOT/src/omsci_omega_singularity_fabric.om" "$ROOT/build/omsci_omega_singularity_fabric"
compile_om "$ROOT/src/omsci_omega_singularity_fabric_publish.om" "$ROOT/build/omsci_omega_singularity_fabric_publish"
compile_om "$ROOT/src/omsci_trillion_droid_om2_fabric.om" "$ROOT/build/omsci_trillion_droid_om2_fabric"
compile_om "$ROOT/src/omsci_trillion_droid_om2_fabric_publish.om" "$ROOT/build/omsci_trillion_droid_om2_fabric_publish"
compile_om "$ROOT/src/omsci_hec_n8_deep_frontier.om" "$ROOT/build/omsci_hec_n8_deep_frontier"
compile_om "$ROOT/src/omsci_hec_n8_deep_frontier_publish.om" "$ROOT/build/omsci_hec_n8_deep_frontier_publish"
compile_om "$ROOT/src/omsci_hec_n9_first_orbits.om" "$ROOT/build/omsci_hec_n9_first_orbits"
compile_om "$ROOT/src/omsci_hec_n9_first_orbits_publish.om" "$ROOT/build/omsci_hec_n9_first_orbits_publish"
compile_om "$ROOT/src/omsci_fmm_zt_additions_collider.om" "$ROOT/build/omsci_fmm_zt_additions_collider"
compile_om "$ROOT/src/omsci_fmm_zt_additions_collider_publish.om" "$ROOT/build/omsci_fmm_zt_additions_collider_publish"
compile_om "$ROOT/src/omsci_brouwer_cwc_d12_world_records.om" "$ROOT/build/omsci_brouwer_cwc_d12_world_records"
compile_om "$ROOT/src/omsci_brouwer_cwc_d12_world_records_publish.om" "$ROOT/build/omsci_brouwer_cwc_d12_world_records_publish"
compile_om "$ROOT/src/omsci_signed_difference_sets_29_world_records.om" "$ROOT/build/omsci_signed_difference_sets_29_world_records"
compile_om "$ROOT/src/omsci_signed_difference_sets_29_world_records_publish.om" "$ROOT/build/omsci_signed_difference_sets_29_world_records_publish"
compile_om "$ROOT/src/omsci_fmm_zt_additions_wave2_collider.om" "$ROOT/build/omsci_fmm_zt_additions_wave2_collider"
compile_om "$ROOT/src/omsci_fmm_zt_additions_wave2_collider_publish.om" "$ROOT/build/omsci_fmm_zt_additions_wave2_collider_publish"
compile_om "$ROOT/src/omsci_omzk01_goldilocks_fp2_stark.om" "$ROOT/build/omsci_omzk01_goldilocks_fp2_stark"
compile_om "$ROOT/src/omsci_omzk01_goldilocks_fp2_stark_publish.om" "$ROOT/build/omsci_omzk01_goldilocks_fp2_stark_publish"
compile_om "$ROOT/src/omsci_labs_17_world_records_n228_268.om" "$ROOT/build/omsci_labs_17_world_records_n228_268"
compile_om "$ROOT/src/omsci_labs_17_world_records_n228_268_publish.om" "$ROOT/build/omsci_labs_17_world_records_n228_268_publish"
compile_om "$ROOT/src/omsci_labs_16_world_records_n270_300.om" "$ROOT/build/omsci_labs_16_world_records_n270_300"
compile_om "$ROOT/src/omsci_labs_16_world_records_n270_300_publish.om" "$ROOT/build/omsci_labs_16_world_records_n270_300_publish"
compile_om "$ROOT/src/omsci_omfhe01_rlwe_bfv_n4096_depth2.om" "$ROOT/build/omsci_omfhe01_rlwe_bfv_n4096_depth2"
compile_om "$ROOT/src/omsci_omfhe01_rlwe_bfv_n4096_depth2_publish.om" "$ROOT/build/omsci_omfhe01_rlwe_bfv_n4096_depth2_publish"
compile_om "$ROOT/src/omsci_butson_hadamard_bh46_bh74_6.om" "$ROOT/build/omsci_butson_hadamard_bh46_bh74_6"
compile_om "$ROOT/src/omsci_butson_hadamard_bh46_bh74_6_publish.om" "$ROOT/build/omsci_butson_hadamard_bh46_bh74_6_publish"
compile_om "$ROOT/src/omsci_labs_14_world_records_n318_391.om" "$ROOT/build/omsci_labs_14_world_records_n318_391"
compile_om "$ROOT/src/omsci_labs_14_world_records_n318_391_publish.om" "$ROOT/build/omsci_labs_14_world_records_n318_391_publish"
compile_om "$ROOT/src/omsci_omfhe02_rlwe_bfv_n8192_depth4.om" "$ROOT/build/omsci_omfhe02_rlwe_bfv_n8192_depth4"
compile_om "$ROOT/src/omsci_omfhe02_rlwe_bfv_n8192_depth4_publish.om" "$ROOT/build/omsci_omfhe02_rlwe_bfv_n8192_depth4_publish"
compile_om "$ROOT/src/omsci_labs_10_world_records_n204_537.om" "$ROOT/build/omsci_labs_10_world_records_n204_537"
compile_om "$ROOT/src/omsci_labs_10_world_records_n204_537_publish.om" "$ROOT/build/omsci_labs_10_world_records_n204_537_publish"
compile_om "$ROOT/src/omsci_omzk03_labs234_fp2_stark.om" "$ROOT/build/omsci_omzk03_labs234_fp2_stark"
compile_om "$ROOT/src/omsci_omzk03_labs234_fp2_stark_publish.om" "$ROOT/build/omsci_omzk03_labs234_fp2_stark_publish"
compile_om "$ROOT/src/omsci_butson_hadamard_bh122_6.om" "$ROOT/build/omsci_butson_hadamard_bh122_6"
compile_om "$ROOT/src/omsci_butson_hadamard_bh122_6_publish.om" "$ROOT/build/omsci_butson_hadamard_bh122_6_publish"
compile_om "$ROOT/src/omsci_labs_8_world_records_n235_442.om" "$ROOT/build/omsci_labs_8_world_records_n235_442"
compile_om "$ROOT/src/omsci_labs_8_world_records_n235_442_publish.om" "$ROOT/build/omsci_labs_8_world_records_n235_442_publish"
compile_om "$ROOT/src/omsci_omzk04_bh46_fp2_stark.om" "$ROOT/build/omsci_omzk04_bh46_fp2_stark"
compile_om "$ROOT/src/omsci_omzk04_bh46_fp2_stark_publish.om" "$ROOT/build/omsci_omzk04_bh46_fp2_stark_publish"
compile_om "$ROOT/src/omsci_omfhe03_labs235_depth2_bfv.om" "$ROOT/build/omsci_omfhe03_labs235_depth2_bfv"
compile_om "$ROOT/src/omsci_omfhe03_labs235_depth2_bfv_publish.om" "$ROOT/build/omsci_omfhe03_labs235_depth2_bfv_publish"
compile_om "$ROOT/src/omsci_can_ca333_t4_k24_v3_world_record.om" "$ROOT/build/omsci_can_ca333_t4_k24_v3_world_record"
compile_om "$ROOT/src/omsci_can_ca333_t4_k24_v3_world_record_publish.om" "$ROOT/build/omsci_can_ca333_t4_k24_v3_world_record_publish"
compile_om "$ROOT/src/omsci_labs_7_world_records_n528_586.om" "$ROOT/build/omsci_labs_7_world_records_n528_586"
compile_om "$ROOT/src/omsci_labs_7_world_records_n528_586_publish.om" "$ROOT/build/omsci_labs_7_world_records_n528_586_publish"
compile_om "$ROOT/src/omsci_omzk05_bh122_fp2_stark.om" "$ROOT/build/omsci_omzk05_bh122_fp2_stark"
compile_om "$ROOT/src/omsci_omzk05_bh122_fp2_stark_publish.om" "$ROOT/build/omsci_omzk05_bh122_fp2_stark_publish"
compile_om "$ROOT/src/omsci_omzk06_can333_fp2_stark.om" "$ROOT/build/omsci_omzk06_can333_fp2_stark"
compile_om "$ROOT/src/omsci_omzk06_can333_fp2_stark_publish.om" "$ROOT/build/omsci_omzk06_can333_fp2_stark_publish"
compile_om "$ROOT/src/omsci_omfhe04_rlwe_bfv_n16384_depth6.om" "$ROOT/build/omsci_omfhe04_rlwe_bfv_n16384_depth6"
compile_om "$ROOT/src/omsci_omfhe04_rlwe_bfv_n16384_depth6_publish.om" "$ROOT/build/omsci_omfhe04_rlwe_bfv_n16384_depth6_publish"
compile_om "$ROOT/src/omsci_butson_hadamard_bh202_6.om" "$ROOT/build/omsci_butson_hadamard_bh202_6"
compile_om "$ROOT/src/omsci_butson_hadamard_bh202_6_publish.om" "$ROOT/build/omsci_butson_hadamard_bh202_6_publish"
compile_om "$ROOT/src/omsci_butson_hadamard_bh110_bh146_6.om" "$ROOT/build/omsci_butson_hadamard_bh110_bh146_6"
compile_om "$ROOT/src/omsci_butson_hadamard_bh110_bh146_6_publish.om" "$ROOT/build/omsci_butson_hadamard_bh110_bh146_6_publish"
compile_om "$ROOT/src/omsci_can_ca270_t4_k18_v3_world_record.om" "$ROOT/build/omsci_can_ca270_t4_k18_v3_world_record"
compile_om "$ROOT/src/omsci_can_ca270_t4_k18_v3_world_record_publish.om" "$ROOT/build/omsci_can_ca270_t4_k18_v3_world_record_publish"
compile_om "$ROOT/src/omsci_omzk07_labs586_fp2_stark.om" "$ROOT/build/omsci_omzk07_labs586_fp2_stark"
compile_om "$ROOT/src/omsci_omzk07_labs586_fp2_stark_publish.om" "$ROOT/build/omsci_omzk07_labs586_fp2_stark_publish"
compile_om "$ROOT/src/omsci_wormhole_world_network.om" "$ROOT/build/omsci_wormhole_world_network"
compile_om "$ROOT/src/omsci_wormhole_world_network_publish.om" "$ROOT/build/omsci_wormhole_world_network_publish"
compile_om "$ROOT/src/omsci_wormhole_cross_isa_dag.om" "$ROOT/build/omsci_wormhole_cross_isa_dag"
compile_om "$ROOT/src/omsci_wormhole_cross_isa_dag_publish.om" "$ROOT/build/omsci_wormhole_cross_isa_dag_publish"
compile_om "$ROOT/src/omsci_wormhole_zk_fhe_world.om" "$ROOT/build/omsci_wormhole_zk_fhe_world"
compile_om "$ROOT/src/omsci_wormhole_zk_fhe_world_publish.om" "$ROOT/build/omsci_wormhole_zk_fhe_world_publish"
compile_om "$ROOT/src/omsci_butson_hadamard_bh190_6.om" "$ROOT/build/omsci_butson_hadamard_bh190_6"
compile_om "$ROOT/src/omsci_butson_hadamard_bh190_6_publish.om" "$ROOT/build/omsci_butson_hadamard_bh190_6_publish"
compile_om "$ROOT/src/omsci_can_ca887_t4_k23_v4_world_record.om" "$ROOT/build/omsci_can_ca887_t4_k23_v4_world_record"
compile_om "$ROOT/src/omsci_can_ca887_t4_k23_v4_world_record_publish.om" "$ROOT/build/omsci_can_ca887_t4_k23_v4_world_record_publish"
compile_om "$ROOT/src/omsci_labs_high_merit_n225_n226_world_records.om" "$ROOT/build/omsci_labs_high_merit_n225_n226_world_records"
compile_om "$ROOT/src/omsci_labs_high_merit_n225_n226_world_records_publish.om" "$ROOT/build/omsci_labs_high_merit_n225_n226_world_records_publish"
compile_om "$ROOT/src/omsci_qls_six_maxcard_nonclassical_46_202.om" "$ROOT/build/omsci_qls_six_maxcard_nonclassical_46_202"
compile_om "$ROOT/src/omsci_qls_six_maxcard_nonclassical_46_202_publish.om" "$ROOT/build/omsci_qls_six_maxcard_nonclassical_46_202_publish"
compile_om "$ROOT/src/omsci_labs_n108_n118_direct_beats.om" "$ROOT/build/omsci_labs_n108_n118_direct_beats"
compile_om "$ROOT/src/omsci_labs_n108_n118_direct_beats_publish.om" "$ROOT/build/omsci_labs_n108_n118_direct_beats_publish"
compile_om "$ROOT/src/omsci_butson_hadamard_bh242_6_nonkronecker.om" "$ROOT/build/omsci_butson_hadamard_bh242_6_nonkronecker"
compile_om "$ROOT/src/omsci_butson_hadamard_bh242_6_nonkronecker_publish.om" "$ROOT/build/omsci_butson_hadamard_bh242_6_nonkronecker_publish"
compile_om "$ROOT/src/omsci_qecc_252_228_5_and_general_bh_qls_laws.om" "$ROOT/build/omsci_qecc_252_228_5_and_general_bh_qls_laws"
compile_om "$ROOT/src/omsci_qecc_252_228_5_and_general_bh_qls_laws_publish.om" "$ROOT/build/omsci_qecc_252_228_5_and_general_bh_qls_laws_publish"
compile_om "$ROOT/src/omsci_pte10_eisenstein_ideal_world_record.om" "$ROOT/build/omsci_pte10_eisenstein_ideal_world_record"
compile_om "$ROOT/src/omsci_pte10_eisenstein_ideal_world_record_publish.om" "$ROOT/build/omsci_pte10_eisenstein_ideal_world_record_publish"
compile_om "$ROOT/src/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records.om" "$ROOT/build/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records"
compile_om "$ROOT/src/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records_publish.om" "$ROOT/build/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records_publish"
compile_om "$ROOT/src/omsci_qecc_252_210_7_d7_world_record.om" "$ROOT/build/omsci_qecc_252_210_7_d7_world_record"
compile_om "$ROOT/src/omsci_qecc_252_210_7_d7_world_record_publish.om" "$ROOT/build/omsci_qecc_252_210_7_d7_world_record_publish"
compile_om "$ROOT/src/omsci_pte10_zsqrt6_class_number2_pair.om" "$ROOT/build/omsci_pte10_zsqrt6_class_number2_pair"
compile_om "$ROOT/src/omsci_pte10_zsqrt6_class_number2_pair_publish.om" "$ROOT/build/omsci_pte10_zsqrt6_class_number2_pair_publish"
compile_om "$ROOT/src/omsci_pte10_zsqrt2_final_gap_world_record.om" "$ROOT/build/omsci_pte10_zsqrt2_final_gap_world_record"
compile_om "$ROOT/src/omsci_pte10_zsqrt2_final_gap_world_record_publish.om" "$ROOT/build/omsci_pte10_zsqrt2_final_gap_world_record_publish"
compile_om "$ROOT/src/omsci_qecc_252_220_6_d6_world_record.om" "$ROOT/build/omsci_qecc_252_220_6_d6_world_record"
compile_om "$ROOT/src/omsci_qecc_252_220_6_d6_world_record_publish.om" "$ROOT/build/omsci_qecc_252_220_6_d6_world_record_publish"
compile_om "$ROOT/src/omsci_qecc_248_216_6_d6_world_record.om" "$ROOT/build/omsci_qecc_248_216_6_d6_world_record"
compile_om "$ROOT/src/omsci_qecc_248_216_6_d6_world_record_publish.om" "$ROOT/build/omsci_qecc_248_216_6_d6_world_record_publish"
compile_om "$ROOT/src/omsci_fmm_3x3x9_r63_cr207_world_record.om" "$ROOT/build/omsci_fmm_3x3x9_r63_cr207_world_record"
compile_om "$ROOT/src/omsci_fmm_3x3x9_r63_cr207_world_record_publish.om" "$ROOT/build/omsci_fmm_3x3x9_r63_cr207_world_record_publish"
compile_om "$ROOT/src/omsci_fmm_4x5x5_r76_cr251_world_record.om" "$ROOT/build/omsci_fmm_4x5x5_r76_cr251_world_record"
compile_om "$ROOT/src/omsci_fmm_4x5x5_r76_cr251_world_record_publish.om" "$ROOT/build/omsci_fmm_4x5x5_r76_cr251_world_record_publish"
compile_om "$ROOT/src/omsci_fmm_3x3x10_r69_cr258_world_record.om" "$ROOT/build/omsci_fmm_3x3x10_r69_cr258_world_record"
compile_om "$ROOT/src/omsci_fmm_3x3x10_r69_cr258_world_record_publish.om" "$ROOT/build/omsci_fmm_3x3x10_r69_cr258_world_record_publish"
compile_om "$ROOT/src/omsci_fmm_2x2xp_shared_u_quad_world_records.om" "$ROOT/build/omsci_fmm_2x2xp_shared_u_quad_world_records"
compile_om "$ROOT/src/omsci_fmm_2x2xp_shared_u_quad_world_records_publish.om" "$ROOT/build/omsci_fmm_2x2xp_shared_u_quad_world_records_publish"
compile_om "$ROOT/src/omsci_qecc_248_208_7_d7_world_record.om" "$ROOT/build/omsci_qecc_248_208_7_d7_world_record"
compile_om "$ROOT/src/omsci_qecc_248_208_7_d7_world_record_publish.om" "$ROOT/build/omsci_qecc_248_208_7_d7_world_record_publish"
compile_om "$ROOT/src/omsci_qecc_252_204_8_d8_world_record.om" "$ROOT/build/omsci_qecc_252_204_8_d8_world_record"
compile_om "$ROOT/src/omsci_qecc_252_204_8_d8_world_record_publish.om" "$ROOT/build/omsci_qecc_252_204_8_d8_world_record_publish"
compile_om "$ROOT/src/omsci_fmm_2x3xp_hyperoctahedral_triple_records.om" "$ROOT/build/omsci_fmm_2x3xp_hyperoctahedral_triple_records"
compile_om "$ROOT/src/omsci_fmm_2x3xp_hyperoctahedral_triple_records_publish.om" "$ROOT/build/omsci_fmm_2x3xp_hyperoctahedral_triple_records_publish"
compile_om "$ROOT/src/omsci_pte10_real_quadratic_pell_trio.om" "$ROOT/build/omsci_pte10_real_quadratic_pell_trio"
compile_om "$ROOT/src/omsci_pte10_real_quadratic_pell_trio_publish.om" "$ROOT/build/omsci_pte10_real_quadratic_pell_trio_publish"
compile_om "$ROOT/src/omsci_labs_17_world_records_n314_n588.om" "$ROOT/build/omsci_labs_17_world_records_n314_n588"
compile_om "$ROOT/src/omsci_labs_17_world_records_n314_n588_publish.om" "$ROOT/build/omsci_labs_17_world_records_n314_n588_publish"
compile_om "$ROOT/src/omsci_qecc_231_183_8_d8_world_record.om" "$ROOT/build/omsci_qecc_231_183_8_d8_world_record"
compile_om "$ROOT/src/omsci_qecc_231_183_8_d8_world_record_publish.om" "$ROOT/build/omsci_qecc_231_183_8_d8_world_record_publish"
compile_om "$ROOT/src/omsci_omega_genesis_v1.om" "$ROOT/build/omsci_omega_genesis_v1"
compile_om "$ROOT/src/omsci_omega_genesis_v1_publish.om" "$ROOT/build/omsci_omega_genesis_v1_publish"
compile_om "$ROOT/src/omsci_can_t5_v3_ca904_ca770_world_records.om" "$ROOT/build/omsci_can_t5_v3_ca904_ca770_world_records"
compile_om "$ROOT/src/omsci_can_t5_v3_ca904_ca770_world_records_publish.om" "$ROOT/build/omsci_can_t5_v3_ca904_ca770_world_records_publish"
compile_om "$ROOT/src/omsci_circulant_ramanujan_sos_certificates.om" "$ROOT/build/omsci_circulant_ramanujan_sos_certificates"
compile_om "$ROOT/src/omsci_circulant_ramanujan_sos_certificates_publish.om" "$ROOT/build/omsci_circulant_ramanujan_sos_certificates_publish"
compile_om "$ROOT/src/omsci_fmm_strict_rank_9x16x32_2685_world_records.om" "$ROOT/build/omsci_fmm_strict_rank_9x16x32_2685_world_records"
compile_om "$ROOT/src/omsci_fmm_strict_rank_9x16x32_2685_world_records_publish.om" "$ROOT/build/omsci_fmm_strict_rank_9x16x32_2685_world_records_publish"
compile_om "$ROOT/src/omsci_anti_subtour_chain_wall.om" "$ROOT/build/omsci_anti_subtour_chain_wall"
compile_om "$ROOT/src/omsci_anti_subtour_chain_wall_publish.om" "$ROOT/build/omsci_anti_subtour_chain_wall_publish"
compile_om "$ROOT/src/omsci_free_hcompat_2sat_v11.om" "$ROOT/build/omsci_free_hcompat_2sat_v11"
compile_om "$ROOT/src/omsci_free_hcompat_2sat_v11_publish.om" "$ROOT/build/omsci_free_hcompat_2sat_v11_publish"
compile_om "$ROOT/src/omsci_ood_directed_tour_v12.om" "$ROOT/build/omsci_ood_directed_tour_v12"
compile_om "$ROOT/src/omsci_ood_directed_tour_v12_publish.om" "$ROOT/build/omsci_ood_directed_tour_v12_publish"
compile_om "$ROOT/src/omsci_active_pipeline_invention_v13.om" "$ROOT/build/omsci_active_pipeline_invention_v13"
compile_om "$ROOT/src/omsci_active_pipeline_invention_v13_publish.om" "$ROOT/build/omsci_active_pipeline_invention_v13_publish"
compile_om "$ROOT/src/omsci_phase_transition_exact_bnb_v14.om" "$ROOT/build/omsci_phase_transition_exact_bnb_v14"
compile_om "$ROOT/src/omsci_phase_transition_exact_bnb_v14_publish.om" "$ROOT/build/omsci_phase_transition_exact_bnb_v14_publish"
compile_om "$ROOT/src/omsci_blossom_snark_exact_bnb_v15.om" "$ROOT/build/omsci_blossom_snark_exact_bnb_v15"
compile_om "$ROOT/src/omsci_blossom_snark_exact_bnb_v15_publish.om" "$ROOT/build/omsci_blossom_snark_exact_bnb_v15_publish"
compile_om "$ROOT/src/omsci_single_portal_triangle_contraction_ce15.om" "$ROOT/build/omsci_single_portal_triangle_contraction_ce15"
compile_om "$ROOT/src/omsci_single_portal_triangle_contraction_ce15_publish.om" "$ROOT/build/omsci_single_portal_triangle_contraction_ce15_publish"
compile_om "$ROOT/src/omsci_brouwer_cwc_d12_wave2_world_records.om" "$ROOT/build/omsci_brouwer_cwc_d12_wave2_world_records"
compile_om "$ROOT/src/omsci_brouwer_cwc_d12_wave2_world_records_publish.om" "$ROOT/build/omsci_brouwer_cwc_d12_wave2_world_records_publish"
compile_om "$ROOT/src/omsci_three_edge_cut_contraction_v16.om" "$ROOT/build/omsci_three_edge_cut_contraction_v16"
compile_om "$ROOT/src/omsci_three_edge_cut_contraction_v16_publish.om" "$ROOT/build/omsci_three_edge_cut_contraction_v16_publish"
compile_om "$ROOT/src/omsci_four_cut_transfer_cdcl_giants_v17.om" "$ROOT/build/omsci_four_cut_transfer_cdcl_giants_v17"
compile_om "$ROOT/src/omsci_four_cut_transfer_cdcl_giants_v17_publish.om" "$ROOT/build/omsci_four_cut_transfer_cdcl_giants_v17_publish"
compile_om "$ROOT/src/omsci_asymmetric_tsp_chain_bounds_v18.om" "$ROOT/build/omsci_asymmetric_tsp_chain_bounds_v18"
compile_om "$ROOT/src/omsci_asymmetric_tsp_chain_bounds_v18_publish.om" "$ROOT/build/omsci_asymmetric_tsp_chain_bounds_v18_publish"
compile_om "$ROOT/src/omsci_gap_gated_closed_atsp_v19.om" "$ROOT/build/omsci_gap_gated_closed_atsp_v19"
compile_om "$ROOT/src/omsci_gap_gated_closed_atsp_v19_publish.om" "$ROOT/build/omsci_gap_gated_closed_atsp_v19_publish"
compile_om "$ROOT/src/omsci_ten_family_active_meta_invention_v20.om" "$ROOT/build/omsci_ten_family_active_meta_invention_v20"
compile_om "$ROOT/src/omsci_ten_family_active_meta_invention_v20_publish.om" "$ROOT/build/omsci_ten_family_active_meta_invention_v20_publish"
compile_om "$ROOT/src/omsci_directed_hypohamiltonian_discovery_v21.om" "$ROOT/build/omsci_directed_hypohamiltonian_discovery_v21"
compile_om "$ROOT/src/omsci_directed_hypohamiltonian_discovery_v21_publish.om" "$ROOT/build/omsci_directed_hypohamiltonian_discovery_v21_publish"
compile_om "$ROOT/src/omsci_integer_welch_superposition_collider.om" "$ROOT/build/omsci_integer_welch_superposition_collider"
compile_om "$ROOT/src/omsci_integer_welch_superposition_collider_publish.om" "$ROOT/build/omsci_integer_welch_superposition_collider_publish"
compile_om "$ROOT/src/omsci_library_gen.om"      "$ROOT/build/omsci_library_gen"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  compile_om "$ROOT/src/omsci_collider_20core.om" "$ROOT/build/omsci_collider_20core"
  compile_om "$ROOT/src/omsci_pnp_m7_20core.om"   "$ROOT/build/omsci_pnp_m7_20core"
  compile_om "$ROOT/src/omsci_pnp_m8_20core.om"   "$ROOT/build/omsci_pnp_m8_20core"
  compile_om "$ROOT/src/omsci_continuations_20core.om" "$ROOT/build/omsci_continuations_20core"
  compile_om "$ROOT/src/omsci_poset_collider_20core.om" "$ROOT/build/omsci_poset_collider_20core"
  compile_om "$ROOT/src/omsci_photon_collider_20core.om" "$ROOT/build/omsci_photon_collider_20core"
  compile_om "$ROOT/src/omsci_lightcone_entropy_20core.om" "$ROOT/build/omsci_lightcone_entropy_20core"
  compile_om "$ROOT/src/omsci_lhc_collider_20core.om" "$ROOT/build/omsci_lhc_collider_20core"
  compile_om "$ROOT/src/omsci_failure_collider_20core.om" "$ROOT/build/omsci_failure_collider_20core"
  compile_om "$ROOT/src/omsci_qcircuit_lookahead_20core.om" "$ROOT/build/omsci_qcircuit_lookahead_20core"
  compile_om "$ROOT/src/omsci_mcsp_witt_ghost_20core.om" "$ROOT/build/omsci_mcsp_witt_ghost_20core"
  compile_om "$ROOT/src/omsci_matmul4x4_hensel_20core.om" "$ROOT/build/omsci_matmul4x4_hensel_20core"
  compile_om "$ROOT/src/omsci_su2_wilson_rg_20core.om" "$ROOT/build/omsci_su2_wilson_rg_20core"
  compile_om "$ROOT/src/omsci_bsd_noncm_murmuration_harmonics_20core.om" "$ROOT/build/omsci_bsd_noncm_murmuration_harmonics_20core"
  compile_om "$ROOT/src/omsci_bsd_cubic_twist_3selmer_20core.om" "$ROOT/build/omsci_bsd_cubic_twist_3selmer_20core"
  compile_om "$ROOT/src/omsci_golomb_sidon_20core.om" "$ROOT/build/omsci_golomb_sidon_20core"
  compile_om "$ROOT/src/omsci_hadamard_williamson_20core.om" "$ROOT/build/omsci_hadamard_williamson_20core"
  compile_om "$ROOT/src/omsci_vdw_schur_20core.om" "$ROOT/build/omsci_vdw_schur_20core"
  compile_om "$ROOT/src/omsci_collatz_2adic_cycle_20core.om" "$ROOT/build/omsci_collatz_2adic_cycle_20core"
  compile_om "$ROOT/src/omsci_abc_frey_szpiro_bsd_collider_20core.om" "$ROOT/build/omsci_abc_frey_szpiro_bsd_collider_20core"
  compile_om "$ROOT/src/omsci_pell_cf_class_number_20core.om" "$ROOT/build/omsci_pell_cf_class_number_20core"
  compile_om "$ROOT/src/omsci_mertens_chebyshev_20core.om" "$ROOT/build/omsci_mertens_chebyshev_20core"
  compile_om "$ROOT/src/omsci_waring_sums_of_powers_20core.om" "$ROOT/build/omsci_waring_sums_of_powers_20core"
  compile_om "$ROOT/src/omsci_partition_ramanujan_20core.om" "$ROOT/build/omsci_partition_ramanujan_20core"
  compile_om "$ROOT/src/omsci_bsd_rank4_higher_derivatives_20core.om" "$ROOT/build/omsci_bsd_rank4_higher_derivatives_20core"
fi

echo "[2/6] Running OMSC01 core epistemic engine + 6 adversarial negative controls..."
"$ROOT/build/omsci_core" < /dev/null

echo "[3/6] Emitting & cryptographically verifying 672-byte inaugural, vpvnp_audit & silicon_collider capsules..."
printf 'CAPS' | "$ROOT/build/omsci_core" > "$ROOT/paper/inaugural.omp"
{ printf 'VERI'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_vpvnp_audit" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_vpvnp_audit" > "$ROOT/paper/vpvnp_audit.omp"
{ printf 'VERI'; cat "$ROOT/paper/vpvnp_audit.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_collider" > "$ROOT/paper/silicon_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/silicon_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pnp_m7" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pnp_m7" > "$ROOT/paper/pnp_witt_frontier.omp"
{ printf 'VERI'; cat "$ROOT/paper/pnp_witt_frontier.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pnp_m8" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pnp_m8" > "$ROOT/paper/pnp_quadrillion_cumulant.omp"
{ printf 'VERI'; cat "$ROOT/paper/pnp_quadrillion_cumulant.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_principia" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_principia" > "$ROOT/paper/omega_principia.omp"
{ printf 'VERI'; cat "$ROOT/paper/omega_principia.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_continuations" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_continuations" > "$ROOT/paper/continuation_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/continuation_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_edge_tls" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_edge_tls" > "$ROOT/paper/zero_c_edge_tls13.omp"
{ printf 'VERI'; cat "$ROOT/paper/zero_c_edge_tls13.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_vfio_gb10" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_vfio_gb10" > "$ROOT/paper/driverless_smmu_vfio_gb10.omp"
{ printf 'VERI'; cat "$ROOT/paper/driverless_smmu_vfio_gb10.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_droids_om2" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_droids_om2" > "$ROOT/paper/non_english_om2_droids.omp"
{ printf 'VERI'; cat "$ROOT/paper/non_english_om2_droids.omp"; } | "$ROOT/build/omsci_core"
printf 'POS0' | "$ROOT/build/omsci_clockfree_pipe_test" | "$ROOT/build/omsci_clockfree_ctrl" > "$ROOT/build/clockfree_pos.out"
{ printf 'CHK0'; cat "$ROOT/build/clockfree_pos.out"; } | "$ROOT/build/omsci_clockfree_pipe_test"
rm -f "$ROOT/build/clockfree_pos.out"
set +e
printf 'CYC0' | "$ROOT/build/omsci_clockfree_pipe_test" | "$ROOT/build/omsci_clockfree_ctrl" >/dev/null
CF_CYC_RC="$?"
set -e
if [ "$CF_CYC_RC" -ne 4 ]; then
  echo "FAIL: clockfree closed-loop cycle was not refused with rc=4 (got $CF_CYC_RC)" >&2
  exit 1
fi
echo "  clockfree_ctrl_pipe PASS pos_20op=ok neg_ctrl_closed_loop_rc=4"
"$ROOT/build/omsci_wave_particle_loop" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_wave_particle_loop" > "$ROOT/paper/wave_particle_loop.omp"
{ printf 'VERI'; cat "$ROOT/paper/wave_particle_loop.omp"; } | "$ROOT/build/omsci_core"
BELL_M2="$(printf '2' | "$ROOT/build/omsci_bell_compression" | tail -n 1)"
BELL_SHUF="$(printf 'SHUF' | "$ROOT/build/omsci_bell_collider" | "$ROOT/build/omsci_bell_compression" | tail -n 1)"
BELL_PRBX="$(printf 'PRBX' | "$ROOT/build/omsci_bell_collider" | "$ROOT/build/omsci_bell_compression" | tail -n 1)"
if [ "$BELL_M2" != "7003" ] || [ "$BELL_SHUF" != "8738" ] || [ "$BELL_PRBX" != "6146" ]; then
  echo "FAIL: bell live mode-3 pipe mismatch (m2=$BELL_M2 shuf=$BELL_SHUF prbx=$BELL_PRBX)" >&2
  exit 1
fi
echo "  bell_mode3_live_pipes PASS bell=7003 shuf_822781=8738 prbox_s4=6146"
"$ROOT/build/omsci_bell_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_bell_collider" > "$ROOT/paper/bell_compression_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/bell_compression_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_clockfree_layers" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_clockfree_layers" > "$ROOT/paper/clockfree_layers.omp"
{ printf 'VERI'; cat "$ROOT/paper/clockfree_layers.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omega_trace" selftest < /dev/null
set +e
"$ROOT/build/omega_trace" demo3-strict < /dev/null >/dev/null
OT_CYC_RC="$?"
set -e
if [ "$OT_CYC_RC" -ne 4 ]; then
  echo "FAIL: omega_trace demo3-strict deadlock was not refused with rc=4 (got $OT_CYC_RC)" >&2
  exit 1
fi
echo "  omega_trace_demo3_strict_neg_ctrl PASS rc=4"
printf 'CAPS' | "$ROOT/build/omega_trace" > "$ROOT/paper/omega_trace_debugger.omp"
{ printf 'VERI'; cat "$ROOT/paper/omega_trace_debugger.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_poset_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_poset_collider" > "$ROOT/paper/clockfree_sorting_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/clockfree_sorting_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omega_pnp" selftest < /dev/null
set +e
"$ROOT/build/omega_pnp" demo3-strict < /dev/null >/dev/null
OP_D3_RC="$?"
"$ROOT/build/omega_pnp" demo4-strict < /dev/null >/dev/null
OP_D4_RC="$?"
set -e
if [ "$OP_D3_RC" -ne 5 ] || [ "$OP_D4_RC" -ne 6 ]; then
  echo "FAIL: omega_pnp strict negative controls mismatch (d3=$OP_D3_RC d4=$OP_D4_RC)" >&2
  exit 1
fi
echo "  omega_pnp_strict_neg_ctrls PASS demo3_rc=5 demo4_rc=6"
printf 'CAPS' | "$ROOT/build/omega_pnp" > "$ROOT/paper/omega_pnp_debugger.omp"
{ printf 'VERI'; cat "$ROOT/paper/omega_pnp_debugger.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_photon_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_photon_collider" > "$ROOT/paper/photon_pair_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/photon_pair_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_lightcone_entropy" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_lightcone_entropy" > "$ROOT/paper/causal_lightcone_entropy.omp"
{ printf 'VERI'; cat "$ROOT/paper/causal_lightcone_entropy.omp"; } | "$ROOT/build/omsci_core"
set +e
"$ROOT/build/omega_lhc" jets-cone-strict >/dev/null
LHC_J_RC="$?"
"$ROOT/build/omega_lhc" pileup-strict >/dev/null
LHC_P_RC="$?"
"$ROOT/build/omega_lhc" daq-tamper-strict >/dev/null
LHC_D_RC="$?"
set -e
if [ "$LHC_J_RC" -ne 5 ] || [ "$LHC_P_RC" -ne 4 ] || [ "$LHC_D_RC" -ne 7 ]; then
  echo "FAIL: omega_lhc strict controls mismatch (jets=$LHC_J_RC pileup=$LHC_P_RC daq=$LHC_D_RC)" >&2
  exit 1
fi
"$ROOT/build/omega_lhc" emit-csv | "$ROOT/build/omega_lhc" analyze >/dev/null
"$ROOT/build/omega_lhc" < /dev/null
printf 'CAPS' | "$ROOT/build/omega_lhc" > "$ROOT/paper/lhc_silicon_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/lhc_silicon_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_failure_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_failure_collider" > "$ROOT/paper/point_of_failure_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/point_of_failure_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_quantum_sorting" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_quantum_sorting" > "$ROOT/paper/super_shannon_quantum_sorting.omp"
{ printf 'VERI'; cat "$ROOT/paper/super_shannon_quantum_sorting.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_qcircuit_lookahead" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_qcircuit_lookahead" > "$ROOT/paper/quantum_circuit_decoherence_lookahead.omp"
{ printf 'VERI'; cat "$ROOT/paper/quantum_circuit_decoherence_lookahead.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_horizon_idastar" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_horizon_idastar" > "$ROOT/paper/horizon_lookahead_admissible_idastar.omp"
{ printf 'VERI'; cat "$ROOT/paper/horizon_lookahead_admissible_idastar.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_gb10_vfio_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_gb10_vfio_collider" > "$ROOT/paper/gb10_vfio_silicon_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/gb10_vfio_silicon_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_cern_open_discovery" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_cern_open_discovery" > "$ROOT/paper/cern_open_discovery.omp"
{ printf 'VERI'; cat "$ROOT/paper/cern_open_discovery.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_dfs_hybrid_frontier" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_dfs_hybrid_frontier" > "$ROOT/paper/super_shannon_dfs_hybrid_frontier.omp"
{ printf 'VERI'; cat "$ROOT/paper/super_shannon_dfs_hybrid_frontier.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_swap_fiber_asymptotic" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_swap_fiber_asymptotic" > "$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.omp"
{ printf 'VERI'; cat "$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_sp_t3_quantum_sorting" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_sp_t3_quantum_sorting" > "$ROOT/paper/sp_cancellation_t3_quantum_sorting.omp"
{ printf 'VERI'; cat "$ROOT/paper/sp_cancellation_t3_quantum_sorting.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_clockfree_lfp_hc" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_clockfree_lfp_hc" > "$ROOT/paper/clockfree_lfp_hc.omp"
{ printf 'VERI'; cat "$ROOT/paper/clockfree_lfp_hc.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_subtour_lfp" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_subtour_lfp" > "$ROOT/paper/subtour_elimination_lfp.omp"
{ printf 'VERI'; cat "$ROOT/paper/subtour_elimination_lfp.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_millennium_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_millennium_collider" > "$ROOT/paper/millennium_math_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/millennium_math_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_bsd_collider" "$ROOT/paper/bsd_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_ultrametric_bipartite" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_ultrametric_bipartite" > "$ROOT/paper/ultrametric_bipartite_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/ultrametric_bipartite_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  # The release gate exercises the SM121 simulators. Run the separate
  # physical workload only inside its reserved hardware window.
  "$ROOT/build/omsci_ultrametric_bipartite_sm121_gemm" --sim
fi
"$ROOT/build/omsci_open_kissing_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_open_kissing_collider" > "$ROOT/paper/open_kissing_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/open_kissing_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_open_kissing_sm121_gemm" --sim
fi
"$ROOT/build/omsci_bsd_cassels_tate_4selmer" "$ROOT/paper/bsd_cassels_tate_4selmer.omp"
{ printf 'VERI'; cat "$ROOT/paper/bsd_cassels_tate_4selmer.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_mcsp_witt_ghost" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_mcsp_witt_ghost" > "$ROOT/paper/mcsp_witt_ghost_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/mcsp_witt_ghost_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_mcsp_witt_ghost_sm121_gemm" --sim
fi
"$ROOT/build/omsci_matmul4x4_hensel" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_matmul4x4_hensel" > "$ROOT/paper/matmul4x4_hensel_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/matmul4x4_hensel_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_matmul4x4_sm121_gemm" --sim
fi
"$ROOT/build/omsci_su2_wilson_rg_tomography" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_su2_wilson_rg_tomography" > "$ROOT/paper/su2_wilson_rg_tomography_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/su2_wilson_rg_tomography_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_su2_wilson_rg_sm121_gemm" --sim
fi
"$ROOT/build/omsci_bsd_noncm_murmuration_harmonics" "$ROOT/paper/bsd_noncm_murmuration_harmonics.omp"
{ printf 'VERI'; cat "$ROOT/paper/bsd_noncm_murmuration_harmonics.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_bsd_cubic_twist_3selmer" "$ROOT/paper/bsd_cubic_twist_3selmer.omp"
{ printf 'VERI'; cat "$ROOT/paper/bsd_cubic_twist_3selmer.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_navier_stokes_biot_savart" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_navier_stokes_biot_savart" > "$ROOT/paper/navier_stokes_biot_savart_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/navier_stokes_biot_savart_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_navier_stokes_biot_savart_sm121_gemm" --sim
fi
"$ROOT/build/omsci_asymmetric_bipartite_witt" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_asymmetric_bipartite_witt" > "$ROOT/paper/asymmetric_bipartite_witt_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/asymmetric_bipartite_witt_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_asymmetric_bipartite_sm121_gemm" --sim
fi
"$ROOT/build/omsci_ramsey_circulant_paley" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_ramsey_circulant_paley" > "$ROOT/paper/ramsey_circulant_paley_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/ramsey_circulant_paley_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_ramsey_circulant_sm121_gemm" --sim
fi
"$ROOT/build/omsci_golomb_sidon_ruler" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_golomb_sidon_ruler" > "$ROOT/paper/golomb_sidon_ruler_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/golomb_sidon_ruler_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_golomb_sidon_sm121_gemm" --sim
fi
printf 'CAPS' | "$ROOT/build/omsci_hadamard_williamson" > "$ROOT/paper/hadamard_williamson_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/hadamard_williamson_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_hadamard_williamson_sm121_gemm" --sim < /dev/null
fi
"$ROOT/build/omsci_vdw_schur_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_vdw_schur_collider" > "$ROOT/paper/van_der_waerden_schur_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/van_der_waerden_schur_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_vdw_schur_sm121_gemm" --sim
fi
"$ROOT/build/omsci_collatz_2adic_cycle" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_collatz_2adic_cycle" > "$ROOT/paper/collatz_2adic_parity_cycle_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/collatz_2adic_parity_cycle_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_collatz_2adic_sm121_gemm" --sim
fi
"$ROOT/build/omsci_abc_frey_szpiro_bsd_collider" "$ROOT/paper/abc_frey_szpiro_bsd_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/abc_frey_szpiro_bsd_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pell_cf_class_number" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pell_cf_class_number" > "$ROOT/paper/pell_cf_class_number_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/pell_cf_class_number_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_pell_cf_sm121_gemm" --sim < /dev/null
fi
"$ROOT/build/omsci_mertens_chebyshev_prime" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_mertens_chebyshev_prime" > "$ROOT/paper/mertens_chebyshev_prime_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/mertens_chebyshev_prime_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_mertens_chebyshev_sm121_gemm" --sim
fi
"$ROOT/build/omsci_waring_sums_of_powers" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_waring_sums_of_powers" > "$ROOT/paper/waring_sums_of_powers_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/waring_sums_of_powers_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_waring_sums_sm121_gemm" --sim
fi
"$ROOT/build/omsci_partition_ramanujan" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_partition_ramanujan" > "$ROOT/paper/partition_ramanujan_congruence_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/partition_ramanujan_congruence_collider.omp"; } | "$ROOT/build/omsci_core"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$ROOT/build/omsci_partition_ramanujan_sm121_gemm" --sim
fi
"$ROOT/build/omsci_bsd_rank4_higher_derivatives" "$ROOT/paper/bsd_rank4_higher_derivatives.omp"
{ printf 'VERI'; cat "$ROOT/paper/bsd_rank4_higher_derivatives.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_discrete_quantum_tur_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_discrete_quantum_tur_collider" > "$ROOT/paper/discrete_quantum_tur_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/discrete_quantum_tur_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omega_million_uring" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omega_million_uring" > "$ROOT/paper/omega_million_uring_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/omega_million_uring_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_matmul_universal_lb_witness" < /dev/null >/dev/null
"$ROOT/build/omsci_matmul_universal_lb" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_matmul_universal_lb" > "$ROOT/paper/matmul_universal_lb.omp"
{ printf 'VERI'; cat "$ROOT/paper/matmul_universal_lb.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_hec_n6_seven_new_facet_orbits" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_hec_n6_seven_new_facet_orbits" > "$ROOT/paper/hec_n6_seven_new_facet_orbits.omp"
{ printf 'VERI'; cat "$ROOT/paper/hec_n6_seven_new_facet_orbits.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_qec_stabilizer_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_qec_stabilizer_world_records" > "$ROOT/paper/qec_stabilizer_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/qec_stabilizer_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_matmul_dyadic_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_matmul_dyadic_world_records" > "$ROOT/paper/matmul_dyadic_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/matmul_dyadic_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_vpvnp_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_vpvnp_collider" > "$ROOT/paper/vpvnp_1pflop_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/vpvnp_1pflop_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_vpvnp_frontier_ext" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_vpvnp_frontier_ext" > "$ROOT/paper/vpvnp_frontier_extensions.omp"
{ printf 'VERI'; cat "$ROOT/paper/vpvnp_frontier_extensions.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_hec_n7_nine_new_facet_orbits" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_hec_n7_nine_new_facet_orbits" > "$ROOT/paper/hec_n7_nine_new_facet_orbits.omp"
{ printf 'VERI'; cat "$ROOT/paper/hec_n7_nine_new_facet_orbits.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_substrate_intelligence_empirical" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_substrate_intelligence_empirical" > "$ROOT/paper/substrate_intelligence_empirical_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/substrate_intelligence_empirical_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_vpvnp_borda_hilbert" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_vpvnp_borda_hilbert" > "$ROOT/paper/vpvnp_borda_hilbert_frontier.omp"
{ printf 'VERI'; cat "$ROOT/paper/vpvnp_borda_hilbert_frontier.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_andw_nine_cwc_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_andw_nine_cwc_world_records" > "$ROOT/paper/andw_nine_cwc_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/andw_nine_cwc_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_ips_boolean_bridge" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_ips_boolean_bridge" > "$ROOT/paper/ips_boolean_bridge.omp"
{ printf 'VERI'; cat "$ROOT/paper/ips_boolean_bridge.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_neural_timeless_decoder" < /dev/null 3>"$ROOT/paper/neural_timeless_om2_code_decoder.omp"
{ printf 'VERI'; cat "$ROOT/paper/neural_timeless_om2_code_decoder.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_valiant_rigidity" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_valiant_rigidity" > "$ROOT/paper/valiant_rigidity_barriers.omp"
{ printf 'VERI'; cat "$ROOT/paper/valiant_rigidity_barriers.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_cat0_mat_contraction" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_cat0_mat_contraction" > "$ROOT/paper/cat0_metric_frontier.omp"
{ printf 'VERI'; cat "$ROOT/paper/cat0_metric_frontier.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_riemann_jensen_dbn" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_riemann_jensen_dbn" > "$ROOT/paper/riemann_jensen_debruijn_newman_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/riemann_jensen_debruijn_newman_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_smolensky_williams" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_smolensky_williams" > "$ROOT/paper/smolensky_williams_ac0p.omp"
{ printf 'VERI'; cat "$ROOT/paper/smolensky_williams_ac0p.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_yang_mills_canyon" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_yang_mills_canyon" > "$ROOT/paper/yang_mills_crossover_canyon_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/yang_mills_crossover_canyon_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_hec_n8_five_new_facet_orbits" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_hec_n8_five_new_facet_orbits" > "$ROOT/paper/hec_n8_five_new_facet_orbits.omp"
{ printf 'VERI'; cat "$ROOT/paper/hec_n8_five_new_facet_orbits.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_flag_k7_matrix_lifting" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_flag_k7_matrix_lifting" > "$ROOT/paper/flag_k7_matrix_lifting.omp"
{ printf 'VERI'; cat "$ROOT/paper/flag_k7_matrix_lifting.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_navier_stokes_dyadic_bkm" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_navier_stokes_dyadic_bkm" > "$ROOT/paper/navier_stokes_dyadic_bkm_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/navier_stokes_dyadic_bkm_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_yang_mills_su3" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_yang_mills_su3" > "$ROOT/paper/yang_mills_su3_mass_gap_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/yang_mills_su3_mass_gap_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_gct_kronecker_spd" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_gct_kronecker_spd" > "$ROOT/paper/gct_kronecker_spd_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/gct_kronecker_spd_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_bsd_higher_rank" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_bsd_higher_rank" > "$ROOT/paper/bsd_higher_rank_regulator_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/bsd_higher_rank_regulator_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_yang_mills_rg_transfer" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_yang_mills_rg_transfer" > "$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_monotone_kw_razborov_tardos" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_monotone_kw_razborov_tardos" > "$ROOT/paper/monotone_kw_razborov_tardos_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/monotone_kw_razborov_tardos_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_autocorr_sidon_sdp" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_autocorr_sidon_sdp" > "$ROOT/paper/autocorr_sidon_sector_sdp.omp"
{ printf 'VERI'; cat "$ROOT/paper/autocorr_sidon_sector_sdp.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_hodge_algebraic_cycles" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_hodge_algebraic_cycles" > "$ROOT/paper/hodge_algebraic_cycles_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/hodge_algebraic_cycles_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_yang_mills_uv_af" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_yang_mills_uv_af" > "$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pvsnp_algebrization_mcsp" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pvsnp_algebrization_mcsp" > "$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_abc_szpiro_ramanujan" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_abc_szpiro_ramanujan" > "$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pvsnp_proof_complexity_tfnp" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pvsnp_proof_complexity_tfnp" > "$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_collatz_syracuse_steiner" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_collatz_syracuse_steiner" > "$ROOT/paper/collatz_syracuse_steiner_cycle_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/collatz_syracuse_steiner_cycle_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_yang_mills_bpst" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_yang_mills_bpst" > "$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_matmul_tensor_rank_lb" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_matmul_tensor_rank_lb" > "$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.omp"
{ printf 'VERI'; cat "$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_yang_mills_closed_surface" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_yang_mills_closed_surface" > "$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp"
{ printf 'VERI'; cat "$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_riemann_jensen_d456" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_riemann_jensen_d456" > "$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.omp"
{ printf 'VERI'; cat "$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_yang_mills_su3_closed_surface" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_yang_mills_su3_closed_surface" > "$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp"
{ printf 'VERI'; cat "$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_ns_high_shell" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_ns_high_shell" > "$ROOT/paper/navier_stokes_high_shell_blowup_cert.omp"
{ printf 'VERI'; cat "$ROOT/paper/navier_stokes_high_shell_blowup_cert.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_bmc_exact_cert" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_bmc_exact_cert" > "$ROOT/paper/boolean_multiplicative_complexity_exact_cert.omp"
{ printf 'VERI'; cat "$ROOT/paper/boolean_multiplicative_complexity_exact_cert.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omega_singularity_fabric" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omega_singularity_fabric" > "$ROOT/paper/omega_singularity_fabric.omp"
{ printf 'VERI'; cat "$ROOT/paper/omega_singularity_fabric.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_trillion_droid_om2_fabric" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_trillion_droid_om2_fabric" > "$ROOT/paper/trillion_droid_om2_fabric.omp"
{ printf 'VERI'; cat "$ROOT/paper/trillion_droid_om2_fabric.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_hec_n8_deep_frontier" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_hec_n8_deep_frontier" > "$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.omp"
{ printf 'VERI'; cat "$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_hec_n9_first_orbits" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_hec_n9_first_orbits" > "$ROOT/paper/hec_n9_first_orbits.omp"
{ printf 'VERI'; cat "$ROOT/paper/hec_n9_first_orbits.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_fmm_zt_additions_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_fmm_zt_additions_collider" > "$ROOT/paper/fmm_zt_additions_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/fmm_zt_additions_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_brouwer_cwc_d12_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_brouwer_cwc_d12_world_records" > "$ROOT/paper/brouwer_cwc_d12_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/brouwer_cwc_d12_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_signed_difference_sets_29_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_signed_difference_sets_29_world_records" > "$ROOT/paper/signed_difference_sets_29_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/signed_difference_sets_29_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_fmm_zt_additions_wave2_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_fmm_zt_additions_wave2_collider" > "$ROOT/paper/fmm_zt_additions_wave2_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/fmm_zt_additions_wave2_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omzk01_goldilocks_fp2_stark" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omzk01_goldilocks_fp2_stark" > "$ROOT/paper/omzk01_goldilocks_fp2_stark.omp"
{ printf 'VERI'; cat "$ROOT/paper/omzk01_goldilocks_fp2_stark.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_labs_17_world_records_n228_268" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_labs_17_world_records_n228_268" > "$ROOT/paper/labs_17_world_records_n228_268.omp"
{ printf 'VERI'; cat "$ROOT/paper/labs_17_world_records_n228_268.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_labs_16_world_records_n270_300" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_labs_16_world_records_n270_300" > "$ROOT/paper/labs_16_world_records_n270_300.omp"
{ printf 'VERI'; cat "$ROOT/paper/labs_16_world_records_n270_300.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omfhe01_rlwe_bfv_n4096_depth2" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omfhe01_rlwe_bfv_n4096_depth2" > "$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.omp"
{ printf 'VERI'; cat "$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_butson_hadamard_bh46_bh74_6" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_butson_hadamard_bh46_bh74_6" > "$ROOT/paper/butson_hadamard_bh46_bh74_6.omp"
{ printf 'VERI'; cat "$ROOT/paper/butson_hadamard_bh46_bh74_6.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_labs_14_world_records_n318_391" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_labs_14_world_records_n318_391" > "$ROOT/paper/labs_14_world_records_n318_391.omp"
{ printf 'VERI'; cat "$ROOT/paper/labs_14_world_records_n318_391.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omfhe02_rlwe_bfv_n8192_depth4" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omfhe02_rlwe_bfv_n8192_depth4" > "$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.omp"
{ printf 'VERI'; cat "$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_labs_10_world_records_n204_537" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_labs_10_world_records_n204_537" > "$ROOT/paper/labs_10_world_records_n204_537.omp"
{ printf 'VERI'; cat "$ROOT/paper/labs_10_world_records_n204_537.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omzk03_labs234_fp2_stark" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omzk03_labs234_fp2_stark" > "$ROOT/paper/omzk03_labs234_fp2_stark.omp"
{ printf 'VERI'; cat "$ROOT/paper/omzk03_labs234_fp2_stark.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_butson_hadamard_bh122_6" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_butson_hadamard_bh122_6" > "$ROOT/paper/butson_hadamard_bh122_6.omp"
{ printf 'VERI'; cat "$ROOT/paper/butson_hadamard_bh122_6.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_labs_8_world_records_n235_442" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_labs_8_world_records_n235_442" > "$ROOT/paper/labs_8_world_records_n235_442.omp"
{ printf 'VERI'; cat "$ROOT/paper/labs_8_world_records_n235_442.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omzk04_bh46_fp2_stark" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omzk04_bh46_fp2_stark" > "$ROOT/paper/omzk04_bh46_fp2_stark.omp"
{ printf 'VERI'; cat "$ROOT/paper/omzk04_bh46_fp2_stark.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omfhe03_labs235_depth2_bfv" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omfhe03_labs235_depth2_bfv" > "$ROOT/paper/omfhe03_labs235_depth2_bfv.omp"
{ printf 'VERI'; cat "$ROOT/paper/omfhe03_labs235_depth2_bfv.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_can_ca333_t4_k24_v3_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_can_ca333_t4_k24_v3_world_record" > "$ROOT/paper/can_ca333_t4_k24_v3_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/can_ca333_t4_k24_v3_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_labs_7_world_records_n528_586" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_labs_7_world_records_n528_586" > "$ROOT/paper/labs_7_world_records_n528_586.omp"
{ printf 'VERI'; cat "$ROOT/paper/labs_7_world_records_n528_586.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omzk05_bh122_fp2_stark" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omzk05_bh122_fp2_stark" > "$ROOT/paper/omzk05_bh122_fp2_stark.omp"
{ printf 'VERI'; cat "$ROOT/paper/omzk05_bh122_fp2_stark.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omzk06_can333_fp2_stark" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omzk06_can333_fp2_stark" > "$ROOT/paper/omzk06_can333_fp2_stark.omp"
{ printf 'VERI'; cat "$ROOT/paper/omzk06_can333_fp2_stark.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omfhe04_rlwe_bfv_n16384_depth6" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omfhe04_rlwe_bfv_n16384_depth6" > "$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.omp"
{ printf 'VERI'; cat "$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_butson_hadamard_bh202_6" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_butson_hadamard_bh202_6" > "$ROOT/paper/butson_hadamard_bh202_6.omp"
{ printf 'VERI'; cat "$ROOT/paper/butson_hadamard_bh202_6.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_butson_hadamard_bh110_bh146_6" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_butson_hadamard_bh110_bh146_6" > "$ROOT/paper/butson_hadamard_bh110_bh146_6.omp"
{ printf 'VERI'; cat "$ROOT/paper/butson_hadamard_bh110_bh146_6.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_can_ca270_t4_k18_v3_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_can_ca270_t4_k18_v3_world_record" > "$ROOT/paper/can_ca270_t4_k18_v3_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/can_ca270_t4_k18_v3_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omzk07_labs586_fp2_stark" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omzk07_labs586_fp2_stark" > "$ROOT/paper/omzk07_labs586_fp2_stark.omp"
{ printf 'VERI'; cat "$ROOT/paper/omzk07_labs586_fp2_stark.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_wormhole_world_network" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_wormhole_world_network" > "$ROOT/paper/wormhole_world_network.omp"
{ printf 'VERI'; cat "$ROOT/paper/wormhole_world_network.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_wormhole_cross_isa_dag" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_wormhole_cross_isa_dag" > "$ROOT/paper/wormhole_cross_isa_dag.omp"
{ printf 'VERI'; cat "$ROOT/paper/wormhole_cross_isa_dag.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_wormhole_zk_fhe_world" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_wormhole_zk_fhe_world" > "$ROOT/paper/wormhole_zk_fhe_world.omp"
{ printf 'VERI'; cat "$ROOT/paper/wormhole_zk_fhe_world.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_butson_hadamard_bh190_6" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_butson_hadamard_bh190_6" > "$ROOT/paper/butson_hadamard_bh190_6.omp"
{ printf 'VERI'; cat "$ROOT/paper/butson_hadamard_bh190_6.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_can_ca887_t4_k23_v4_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_can_ca887_t4_k23_v4_world_record" > "$ROOT/paper/can_ca887_t4_k23_v4_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/can_ca887_t4_k23_v4_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_labs_high_merit_n225_n226_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_labs_high_merit_n225_n226_world_records" > "$ROOT/paper/labs_high_merit_n225_n226_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/labs_high_merit_n225_n226_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_qls_six_maxcard_nonclassical_46_202" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_qls_six_maxcard_nonclassical_46_202" > "$ROOT/paper/qls_six_maxcard_nonclassical_46_202.omp"
{ printf 'VERI'; cat "$ROOT/paper/qls_six_maxcard_nonclassical_46_202.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_labs_n108_n118_direct_beats" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_labs_n108_n118_direct_beats" > "$ROOT/paper/labs_n108_n118_direct_beats.omp"
{ printf 'VERI'; cat "$ROOT/paper/labs_n108_n118_direct_beats.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_butson_hadamard_bh242_6_nonkronecker" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_butson_hadamard_bh242_6_nonkronecker" > "$ROOT/paper/butson_hadamard_bh242_6_nonkronecker.omp"
{ printf 'VERI'; cat "$ROOT/paper/butson_hadamard_bh242_6_nonkronecker.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_qecc_252_228_5_and_general_bh_qls_laws" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_qecc_252_228_5_and_general_bh_qls_laws" > "$ROOT/paper/qecc_252_228_5_and_general_bh_qls_laws.omp"
{ printf 'VERI'; cat "$ROOT/paper/qecc_252_228_5_and_general_bh_qls_laws.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pte10_eisenstein_ideal_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pte10_eisenstein_ideal_world_record" > "$ROOT/paper/pte10_eisenstein_ideal_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/pte10_eisenstein_ideal_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records" > "$ROOT/paper/can_ca335_k25_ca336_k26_t4_v3_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/can_ca335_k25_ca336_k26_t4_v3_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_qecc_252_210_7_d7_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_qecc_252_210_7_d7_world_record" > "$ROOT/paper/qecc_252_210_7_d7_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/qecc_252_210_7_d7_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pte10_zsqrt6_class_number2_pair" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pte10_zsqrt6_class_number2_pair" > "$ROOT/paper/pte10_zsqrt6_class_number2_pair.omp"
{ printf 'VERI'; cat "$ROOT/paper/pte10_zsqrt6_class_number2_pair.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pte10_zsqrt2_final_gap_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pte10_zsqrt2_final_gap_world_record" > "$ROOT/paper/pte10_zsqrt2_final_gap_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/pte10_zsqrt2_final_gap_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_qecc_252_220_6_d6_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_qecc_252_220_6_d6_world_record" > "$ROOT/paper/qecc_252_220_6_d6_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/qecc_252_220_6_d6_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_qecc_248_216_6_d6_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_qecc_248_216_6_d6_world_record" > "$ROOT/paper/qecc_248_216_6_d6_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/qecc_248_216_6_d6_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_fmm_3x3x9_r63_cr207_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_fmm_3x3x9_r63_cr207_world_record" > "$ROOT/paper/fmm_3x3x9_r63_cr207_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/fmm_3x3x9_r63_cr207_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_fmm_4x5x5_r76_cr251_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_fmm_4x5x5_r76_cr251_world_record" > "$ROOT/paper/fmm_4x5x5_r76_cr251_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/fmm_4x5x5_r76_cr251_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_fmm_3x3x10_r69_cr258_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_fmm_3x3x10_r69_cr258_world_record" > "$ROOT/paper/fmm_3x3x10_r69_cr258_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/fmm_3x3x10_r69_cr258_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_fmm_2x2xp_shared_u_quad_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_fmm_2x2xp_shared_u_quad_world_records" > "$ROOT/paper/fmm_2x2xp_shared_u_quad_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/fmm_2x2xp_shared_u_quad_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_qecc_248_208_7_d7_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_qecc_248_208_7_d7_world_record" > "$ROOT/paper/qecc_248_208_7_d7_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/qecc_248_208_7_d7_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_qecc_252_204_8_d8_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_qecc_252_204_8_d8_world_record" > "$ROOT/paper/qecc_252_204_8_d8_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/qecc_252_204_8_d8_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_fmm_2x3xp_hyperoctahedral_triple_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_fmm_2x3xp_hyperoctahedral_triple_records" > "$ROOT/paper/fmm_2x3xp_hyperoctahedral_triple_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/fmm_2x3xp_hyperoctahedral_triple_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pte10_real_quadratic_pell_trio" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pte10_real_quadratic_pell_trio" > "$ROOT/paper/pte10_real_quadratic_pell_trio.omp"
{ printf 'VERI'; cat "$ROOT/paper/pte10_real_quadratic_pell_trio.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_labs_17_world_records_n314_n588" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_labs_17_world_records_n314_n588" > "$ROOT/paper/labs_17_world_records_n314_n588.omp"
{ printf 'VERI'; cat "$ROOT/paper/labs_17_world_records_n314_n588.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_qecc_231_183_8_d8_world_record" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_qecc_231_183_8_d8_world_record" > "$ROOT/paper/qecc_231_183_8_d8_world_record.omp"
{ printf 'VERI'; cat "$ROOT/paper/qecc_231_183_8_d8_world_record.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_omega_genesis_v1" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_omega_genesis_v1" > "$ROOT/paper/omega_genesis_v1.omp"
{ printf 'VERI'; cat "$ROOT/paper/omega_genesis_v1.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_can_t5_v3_ca904_ca770_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_can_t5_v3_ca904_ca770_world_records" > "$ROOT/paper/can_t5_v3_ca904_ca770_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/can_t5_v3_ca904_ca770_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_circulant_ramanujan_sos_certificates" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_circulant_ramanujan_sos_certificates" > "$ROOT/paper/circulant_ramanujan_sos_certificates.omp"
{ printf 'VERI'; cat "$ROOT/paper/circulant_ramanujan_sos_certificates.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_fmm_strict_rank_9x16x32_2685_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_fmm_strict_rank_9x16x32_2685_world_records" > "$ROOT/paper/fmm_strict_rank_9x16x32_2685_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/fmm_strict_rank_9x16x32_2685_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_anti_subtour_chain_wall" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_anti_subtour_chain_wall" > "$ROOT/paper/anti_subtour_chain_wall.omp"
{ printf 'VERI'; cat "$ROOT/paper/anti_subtour_chain_wall.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_free_hcompat_2sat_v11" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_free_hcompat_2sat_v11" > "$ROOT/paper/free_hcompat_2sat_v11.omp"
{ printf 'VERI'; cat "$ROOT/paper/free_hcompat_2sat_v11.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_ood_directed_tour_v12" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_ood_directed_tour_v12" > "$ROOT/paper/ood_directed_tour_v12.omp"
{ printf 'VERI'; cat "$ROOT/paper/ood_directed_tour_v12.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_active_pipeline_invention_v13" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_active_pipeline_invention_v13" > "$ROOT/paper/active_pipeline_invention_v13.omp"
{ printf 'VERI'; cat "$ROOT/paper/active_pipeline_invention_v13.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_phase_transition_exact_bnb_v14" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_phase_transition_exact_bnb_v14" > "$ROOT/paper/phase_transition_exact_bnb_v14.omp"
{ printf 'VERI'; cat "$ROOT/paper/phase_transition_exact_bnb_v14.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_blossom_snark_exact_bnb_v15" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_blossom_snark_exact_bnb_v15" > "$ROOT/paper/blossom_snark_exact_bnb_v15.omp"
{ printf 'VERI'; cat "$ROOT/paper/blossom_snark_exact_bnb_v15.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_single_portal_triangle_contraction_ce15" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_single_portal_triangle_contraction_ce15" > "$ROOT/paper/single_portal_triangle_contraction_ce15.omp"
{ printf 'VERI'; cat "$ROOT/paper/single_portal_triangle_contraction_ce15.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_brouwer_cwc_d12_wave2_world_records" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_brouwer_cwc_d12_wave2_world_records" > "$ROOT/paper/brouwer_cwc_d12_wave2_world_records.omp"
{ printf 'VERI'; cat "$ROOT/paper/brouwer_cwc_d12_wave2_world_records.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_three_edge_cut_contraction_v16" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_three_edge_cut_contraction_v16" > "$ROOT/paper/three_edge_cut_contraction_v16.omp"
{ printf 'VERI'; cat "$ROOT/paper/three_edge_cut_contraction_v16.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_four_cut_transfer_cdcl_giants_v17" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_four_cut_transfer_cdcl_giants_v17" > "$ROOT/paper/four_cut_transfer_cdcl_giants_v17.omp"
{ printf 'VERI'; cat "$ROOT/paper/four_cut_transfer_cdcl_giants_v17.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_asymmetric_tsp_chain_bounds_v18" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_asymmetric_tsp_chain_bounds_v18" > "$ROOT/paper/asymmetric_tsp_chain_bounds_v18.omp"
{ printf 'VERI'; cat "$ROOT/paper/asymmetric_tsp_chain_bounds_v18.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_gap_gated_closed_atsp_v19" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_gap_gated_closed_atsp_v19" > "$ROOT/paper/gap_gated_closed_atsp_v19.omp"
{ printf 'VERI'; cat "$ROOT/paper/gap_gated_closed_atsp_v19.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_ten_family_active_meta_invention_v20" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_ten_family_active_meta_invention_v20" > "$ROOT/paper/ten_family_active_meta_invention_v20.omp"
{ printf 'VERI'; cat "$ROOT/paper/ten_family_active_meta_invention_v20.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_directed_hypohamiltonian_discovery_v21" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_directed_hypohamiltonian_discovery_v21" > "$ROOT/paper/directed_hypohamiltonian_discovery_v21.omp"
{ printf 'VERI'; cat "$ROOT/paper/directed_hypohamiltonian_discovery_v21.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_integer_welch_superposition_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_integer_welch_superposition_collider" > "$ROOT/paper/integer_welch_superposition_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/integer_welch_superposition_collider.omp"; } | "$ROOT/build/omsci_core"

echo "[4/6] Translating verified .omp capsules at S9 PUBLISH boundary..."
{ printf 'TEX1'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/paper/paper.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/paper/.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/paper/CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/vpvnp_audit.omp"; } | "$ROOT/build/omsci_vpvnp_publish" > "$ROOT/paper/vpvnp_audit.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/vpvnp_audit.omp"; } | "$ROOT/build/omsci_vpvnp_publish" > "$ROOT/paper/vpvnp_audit.zenodo.json"
{ printf 'TEX1'; cat "$ROOT/paper/silicon_collider.omp"; } | "$ROOT/build/omsci_collider_publish" > "$ROOT/paper/silicon_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/silicon_collider.omp"; } | "$ROOT/build/omsci_collider_publish" > "$ROOT/paper/silicon_collider.zenodo.json"
{ printf 'TEX1'; cat "$ROOT/paper/pnp_witt_frontier.omp"; } | "$ROOT/build/omsci_pnp_publish" > "$ROOT/paper/pnp_witt_frontier.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/pnp_witt_frontier.omp"; } | "$ROOT/build/omsci_pnp_publish" > "$ROOT/paper/pnp_witt_frontier.zenodo.json"
{ printf 'TEX1'; cat "$ROOT/paper/pnp_quadrillion_cumulant.omp"; } | "$ROOT/build/omsci_pnp_m8_publish" > "$ROOT/paper/pnp_quadrillion_cumulant.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/pnp_quadrillion_cumulant.omp"; } | "$ROOT/build/omsci_pnp_m8_publish" > "$ROOT/paper/pnp_quadrillion_cumulant.zenodo.json"
{ printf 'TEX1'; cat "$ROOT/paper/omega_principia.omp"; } | "$ROOT/build/omsci_principia_publish" > "$ROOT/paper/omega_principia.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omega_principia.omp"; } | "$ROOT/build/omsci_principia_publish" > "$ROOT/paper/omega_principia.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omega_principia.omp"; } | "$ROOT/build/omsci_principia_publish" > "$ROOT/paper/omega_principia.cff"
{ printf 'TEX1'; cat "$ROOT/paper/continuation_collider.omp"; } | "$ROOT/build/omsci_continuations_publish" > "$ROOT/paper/continuation_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/continuation_collider.omp"; } | "$ROOT/build/omsci_continuations_publish" > "$ROOT/paper/continuation_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/continuation_collider.omp"; } | "$ROOT/build/omsci_continuations_publish" > "$ROOT/paper/continuation_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/zero_c_edge_tls13.omp"; } | "$ROOT/build/omsci_edge_tls_publish" > "$ROOT/paper/zero_c_edge_tls13.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/zero_c_edge_tls13.omp"; } | "$ROOT/build/omsci_edge_tls_publish" > "$ROOT/paper/zero_c_edge_tls13.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/zero_c_edge_tls13.omp"; } | "$ROOT/build/omsci_edge_tls_publish" > "$ROOT/paper/zero_c_edge_tls13.cff"
{ printf 'TEX1'; cat "$ROOT/paper/driverless_smmu_vfio_gb10.omp"; } | "$ROOT/build/omsci_vfio_gb10_publish" > "$ROOT/paper/driverless_smmu_vfio_gb10.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/driverless_smmu_vfio_gb10.omp"; } | "$ROOT/build/omsci_vfio_gb10_publish" > "$ROOT/paper/driverless_smmu_vfio_gb10.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/driverless_smmu_vfio_gb10.omp"; } | "$ROOT/build/omsci_vfio_gb10_publish" > "$ROOT/paper/driverless_smmu_vfio_gb10.cff"
{ printf 'TEX1'; cat "$ROOT/paper/non_english_om2_droids.omp"; } | "$ROOT/build/omsci_droids_om2_publish" > "$ROOT/paper/non_english_om2_droids.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/non_english_om2_droids.omp"; } | "$ROOT/build/omsci_droids_om2_publish" > "$ROOT/paper/non_english_om2_droids.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/non_english_om2_droids.omp"; } | "$ROOT/build/omsci_droids_om2_publish" > "$ROOT/paper/non_english_om2_droids.cff"
{ printf 'TEX1'; cat "$ROOT/paper/wave_particle_loop.omp"; } | "$ROOT/build/omsci_wave_particle_loop_publish" > "$ROOT/paper/wave_particle_loop.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/wave_particle_loop.omp"; } | "$ROOT/build/omsci_wave_particle_loop_publish" > "$ROOT/paper/wave_particle_loop.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/wave_particle_loop.omp"; } | "$ROOT/build/omsci_wave_particle_loop_publish" > "$ROOT/paper/wave_particle_loop.cff"
{ printf 'TEX1'; cat "$ROOT/paper/bell_compression_collider.omp"; } | "$ROOT/build/omsci_bell_collider_publish" > "$ROOT/paper/bell_compression_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/bell_compression_collider.omp"; } | "$ROOT/build/omsci_bell_collider_publish" > "$ROOT/paper/bell_compression_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/bell_compression_collider.omp"; } | "$ROOT/build/omsci_bell_collider_publish" > "$ROOT/paper/bell_compression_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/clockfree_layers.omp"; } | "$ROOT/build/omsci_clockfree_layers_publish" > "$ROOT/paper/clockfree_layers.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/clockfree_layers.omp"; } | "$ROOT/build/omsci_clockfree_layers_publish" > "$ROOT/paper/clockfree_layers.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/clockfree_layers.omp"; } | "$ROOT/build/omsci_clockfree_layers_publish" > "$ROOT/paper/clockfree_layers.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omega_trace_debugger.omp"; } | "$ROOT/build/omsci_omega_trace_publish" > "$ROOT/paper/omega_trace_debugger.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omega_trace_debugger.omp"; } | "$ROOT/build/omsci_omega_trace_publish" > "$ROOT/paper/omega_trace_debugger.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omega_trace_debugger.omp"; } | "$ROOT/build/omsci_omega_trace_publish" > "$ROOT/paper/omega_trace_debugger.cff"
{ printf 'TEX1'; cat "$ROOT/paper/clockfree_sorting_collider.omp"; } | "$ROOT/build/omsci_poset_collider_publish" > "$ROOT/paper/clockfree_sorting_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/clockfree_sorting_collider.omp"; } | "$ROOT/build/omsci_poset_collider_publish" > "$ROOT/paper/clockfree_sorting_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/clockfree_sorting_collider.omp"; } | "$ROOT/build/omsci_poset_collider_publish" > "$ROOT/paper/clockfree_sorting_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omega_pnp_debugger.omp"; } | "$ROOT/build/omsci_omega_pnp_publish" > "$ROOT/paper/omega_pnp_debugger.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omega_pnp_debugger.omp"; } | "$ROOT/build/omsci_omega_pnp_publish" > "$ROOT/paper/omega_pnp_debugger.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omega_pnp_debugger.omp"; } | "$ROOT/build/omsci_omega_pnp_publish" > "$ROOT/paper/omega_pnp_debugger.cff"
{ printf 'TEX1'; cat "$ROOT/paper/photon_pair_collider.omp"; } | "$ROOT/build/omsci_photon_collider_publish" > "$ROOT/paper/photon_pair_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/photon_pair_collider.omp"; } | "$ROOT/build/omsci_photon_collider_publish" > "$ROOT/paper/photon_pair_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/photon_pair_collider.omp"; } | "$ROOT/build/omsci_photon_collider_publish" > "$ROOT/paper/photon_pair_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/causal_lightcone_entropy.omp"; } | "$ROOT/build/omsci_lightcone_entropy_publish" > "$ROOT/paper/causal_lightcone_entropy.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/causal_lightcone_entropy.omp"; } | "$ROOT/build/omsci_lightcone_entropy_publish" > "$ROOT/paper/causal_lightcone_entropy.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/causal_lightcone_entropy.omp"; } | "$ROOT/build/omsci_lightcone_entropy_publish" > "$ROOT/paper/causal_lightcone_entropy.cff"
{ printf 'TEX1'; cat "$ROOT/paper/lhc_silicon_collider.omp"; } | "$ROOT/build/omsci_lhc_collider_publish" > "$ROOT/paper/lhc_silicon_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/lhc_silicon_collider.omp"; } | "$ROOT/build/omsci_lhc_collider_publish" > "$ROOT/paper/lhc_silicon_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/lhc_silicon_collider.omp"; } | "$ROOT/build/omsci_lhc_collider_publish" > "$ROOT/paper/lhc_silicon_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/point_of_failure_collider.omp"; } | "$ROOT/build/omsci_failure_collider_publish" > "$ROOT/paper/point_of_failure_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/point_of_failure_collider.omp"; } | "$ROOT/build/omsci_failure_collider_publish" > "$ROOT/paper/point_of_failure_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/point_of_failure_collider.omp"; } | "$ROOT/build/omsci_failure_collider_publish" > "$ROOT/paper/point_of_failure_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/super_shannon_quantum_sorting.omp"; } | "$ROOT/build/omsci_quantum_sorting_publish" > "$ROOT/paper/super_shannon_quantum_sorting.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/super_shannon_quantum_sorting.omp"; } | "$ROOT/build/omsci_quantum_sorting_publish" > "$ROOT/paper/super_shannon_quantum_sorting.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/super_shannon_quantum_sorting.omp"; } | "$ROOT/build/omsci_quantum_sorting_publish" > "$ROOT/paper/super_shannon_quantum_sorting.cff"
{ printf 'TEX1'; cat "$ROOT/paper/quantum_circuit_decoherence_lookahead.omp"; } | "$ROOT/build/omsci_qcircuit_lookahead_publish" > "$ROOT/paper/quantum_circuit_decoherence_lookahead.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/quantum_circuit_decoherence_lookahead.omp"; } | "$ROOT/build/omsci_qcircuit_lookahead_publish" > "$ROOT/paper/quantum_circuit_decoherence_lookahead.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/quantum_circuit_decoherence_lookahead.omp"; } | "$ROOT/build/omsci_qcircuit_lookahead_publish" > "$ROOT/paper/quantum_circuit_decoherence_lookahead.cff"
{ printf 'TEX1'; cat "$ROOT/paper/horizon_lookahead_admissible_idastar.omp"; } | "$ROOT/build/omsci_horizon_idastar_publish" > "$ROOT/paper/horizon_lookahead_admissible_idastar.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/horizon_lookahead_admissible_idastar.omp"; } | "$ROOT/build/omsci_horizon_idastar_publish" > "$ROOT/paper/horizon_lookahead_admissible_idastar.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/horizon_lookahead_admissible_idastar.omp"; } | "$ROOT/build/omsci_horizon_idastar_publish" > "$ROOT/paper/horizon_lookahead_admissible_idastar.cff"
{ printf 'TEX1'; cat "$ROOT/paper/gb10_vfio_silicon_collider.omp"; } | "$ROOT/build/omsci_gb10_vfio_collider_publish" > "$ROOT/paper/gb10_vfio_silicon_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/gb10_vfio_silicon_collider.omp"; } | "$ROOT/build/omsci_gb10_vfio_collider_publish" > "$ROOT/paper/gb10_vfio_silicon_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/gb10_vfio_silicon_collider.omp"; } | "$ROOT/build/omsci_gb10_vfio_collider_publish" > "$ROOT/paper/gb10_vfio_silicon_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/cern_open_discovery.omp"; } | "$ROOT/build/omsci_cern_open_discovery_publish" > "$ROOT/paper/cern_open_discovery.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/cern_open_discovery.omp"; } | "$ROOT/build/omsci_cern_open_discovery_publish" > "$ROOT/paper/cern_open_discovery.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/cern_open_discovery.omp"; } | "$ROOT/build/omsci_cern_open_discovery_publish" > "$ROOT/paper/cern_open_discovery.cff"
{ printf 'TEX1'; cat "$ROOT/paper/super_shannon_dfs_hybrid_frontier.omp"; } | "$ROOT/build/omsci_dfs_hybrid_frontier_publish" > "$ROOT/paper/super_shannon_dfs_hybrid_frontier.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/super_shannon_dfs_hybrid_frontier.omp"; } | "$ROOT/build/omsci_dfs_hybrid_frontier_publish" > "$ROOT/paper/super_shannon_dfs_hybrid_frontier.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/super_shannon_dfs_hybrid_frontier.omp"; } | "$ROOT/build/omsci_dfs_hybrid_frontier_publish" > "$ROOT/paper/super_shannon_dfs_hybrid_frontier.cff"
{ printf 'TEX1'; cat "$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.omp"; } | "$ROOT/build/omsci_swap_fiber_asymptotic_publish" > "$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.omp"; } | "$ROOT/build/omsci_swap_fiber_asymptotic_publish" > "$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.omp"; } | "$ROOT/build/omsci_swap_fiber_asymptotic_publish" > "$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.cff"
{ printf 'TEX1'; cat "$ROOT/paper/sp_cancellation_t3_quantum_sorting.omp"; } | "$ROOT/build/omsci_sp_t3_quantum_sorting_publish" > "$ROOT/paper/sp_cancellation_t3_quantum_sorting.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/sp_cancellation_t3_quantum_sorting.omp"; } | "$ROOT/build/omsci_sp_t3_quantum_sorting_publish" > "$ROOT/paper/sp_cancellation_t3_quantum_sorting.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/sp_cancellation_t3_quantum_sorting.omp"; } | "$ROOT/build/omsci_sp_t3_quantum_sorting_publish" > "$ROOT/paper/sp_cancellation_t3_quantum_sorting.cff"
{ printf 'TEX1'; cat "$ROOT/paper/clockfree_lfp_hc.omp"; } | "$ROOT/build/omsci_clockfree_lfp_hc_publish" > "$ROOT/paper/clockfree_lfp_hc.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/clockfree_lfp_hc.omp"; } | "$ROOT/build/omsci_clockfree_lfp_hc_publish" > "$ROOT/paper/clockfree_lfp_hc.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/clockfree_lfp_hc.omp"; } | "$ROOT/build/omsci_clockfree_lfp_hc_publish" > "$ROOT/paper/clockfree_lfp_hc.cff"
{ printf 'TEX1'; cat "$ROOT/paper/subtour_elimination_lfp.omp"; } | "$ROOT/build/omsci_subtour_lfp_publish" > "$ROOT/paper/subtour_elimination_lfp.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/subtour_elimination_lfp.omp"; } | "$ROOT/build/omsci_subtour_lfp_publish" > "$ROOT/paper/subtour_elimination_lfp.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/subtour_elimination_lfp.omp"; } | "$ROOT/build/omsci_subtour_lfp_publish" > "$ROOT/paper/subtour_elimination_lfp.cff"
{ printf 'TEX1'; cat "$ROOT/paper/millennium_math_collider.omp"; } | "$ROOT/build/omsci_millennium_collider_publish" > "$ROOT/paper/millennium_math_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/millennium_math_collider.omp"; } | "$ROOT/build/omsci_millennium_collider_publish" > "$ROOT/paper/millennium_math_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/millennium_math_collider.omp"; } | "$ROOT/build/omsci_millennium_collider_publish" > "$ROOT/paper/millennium_math_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_bsd_collider_publish" > "$ROOT/paper/bsd_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_bsd_collider_publish" > "$ROOT/paper/bsd_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_bsd_collider_publish" > "$ROOT/paper/bsd_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/ultrametric_bipartite_collider.omp"; } | "$ROOT/build/omsci_ultrametric_bipartite_publish" > "$ROOT/paper/ultrametric_bipartite_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/ultrametric_bipartite_collider.omp"; } | "$ROOT/build/omsci_ultrametric_bipartite_publish" > "$ROOT/paper/ultrametric_bipartite_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/ultrametric_bipartite_collider.omp"; } | "$ROOT/build/omsci_ultrametric_bipartite_publish" > "$ROOT/paper/ultrametric_bipartite_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/open_kissing_collider.omp"; } | "$ROOT/build/omsci_open_kissing_publish" > "$ROOT/paper/open_kissing_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/open_kissing_collider.omp"; } | "$ROOT/build/omsci_open_kissing_publish" > "$ROOT/paper/open_kissing_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/open_kissing_collider.omp"; } | "$ROOT/build/omsci_open_kissing_publish" > "$ROOT/paper/open_kissing_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/bsd_cassels_tate_4selmer.omp"; } | "$ROOT/build/omsci_bsd_cassels_tate_4selmer_publish" > "$ROOT/paper/bsd_cassels_tate_4selmer.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/bsd_cassels_tate_4selmer.omp"; } | "$ROOT/build/omsci_bsd_cassels_tate_4selmer_publish" > "$ROOT/paper/bsd_cassels_tate_4selmer.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/bsd_cassels_tate_4selmer.omp"; } | "$ROOT/build/omsci_bsd_cassels_tate_4selmer_publish" > "$ROOT/paper/bsd_cassels_tate_4selmer.cff"
{ printf 'TEX1'; cat "$ROOT/paper/mcsp_witt_ghost_collider.omp"; } | "$ROOT/build/omsci_mcsp_witt_ghost_publish" > "$ROOT/paper/mcsp_witt_ghost_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/mcsp_witt_ghost_collider.omp"; } | "$ROOT/build/omsci_mcsp_witt_ghost_publish" > "$ROOT/paper/mcsp_witt_ghost_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/mcsp_witt_ghost_collider.omp"; } | "$ROOT/build/omsci_mcsp_witt_ghost_publish" > "$ROOT/paper/mcsp_witt_ghost_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/matmul4x4_hensel_collider.omp"; } | "$ROOT/build/omsci_matmul4x4_hensel_publish" > "$ROOT/paper/matmul4x4_hensel_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/matmul4x4_hensel_collider.omp"; } | "$ROOT/build/omsci_matmul4x4_hensel_publish" > "$ROOT/paper/matmul4x4_hensel_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/matmul4x4_hensel_collider.omp"; } | "$ROOT/build/omsci_matmul4x4_hensel_publish" > "$ROOT/paper/matmul4x4_hensel_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/su2_wilson_rg_tomography_collider.omp"; } | "$ROOT/build/omsci_su2_wilson_rg_publish" > "$ROOT/paper/su2_wilson_rg_tomography_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/su2_wilson_rg_tomography_collider.omp"; } | "$ROOT/build/omsci_su2_wilson_rg_publish" > "$ROOT/paper/su2_wilson_rg_tomography_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/su2_wilson_rg_tomography_collider.omp"; } | "$ROOT/build/omsci_su2_wilson_rg_publish" > "$ROOT/paper/su2_wilson_rg_tomography_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/bsd_noncm_murmuration_harmonics.omp"; } | "$ROOT/build/omsci_bsd_noncm_murmuration_harmonics_publish" > "$ROOT/paper/bsd_noncm_murmuration_harmonics.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/bsd_noncm_murmuration_harmonics.omp"; } | "$ROOT/build/omsci_bsd_noncm_murmuration_harmonics_publish" > "$ROOT/paper/bsd_noncm_murmuration_harmonics.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/bsd_noncm_murmuration_harmonics.omp"; } | "$ROOT/build/omsci_bsd_noncm_murmuration_harmonics_publish" > "$ROOT/paper/bsd_noncm_murmuration_harmonics.cff"
{ printf 'TEX1'; cat "$ROOT/paper/bsd_cubic_twist_3selmer.omp"; } | "$ROOT/build/omsci_bsd_cubic_twist_3selmer_publish" > "$ROOT/paper/bsd_cubic_twist_3selmer.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/bsd_cubic_twist_3selmer.omp"; } | "$ROOT/build/omsci_bsd_cubic_twist_3selmer_publish" > "$ROOT/paper/bsd_cubic_twist_3selmer.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/bsd_cubic_twist_3selmer.omp"; } | "$ROOT/build/omsci_bsd_cubic_twist_3selmer_publish" > "$ROOT/paper/bsd_cubic_twist_3selmer.cff"
{ printf 'TEX1'; cat "$ROOT/paper/navier_stokes_biot_savart_collider.omp"; } | "$ROOT/build/omsci_navier_stokes_biot_savart_publish" > "$ROOT/paper/navier_stokes_biot_savart_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/navier_stokes_biot_savart_collider.omp"; } | "$ROOT/build/omsci_navier_stokes_biot_savart_publish" > "$ROOT/paper/navier_stokes_biot_savart_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/navier_stokes_biot_savart_collider.omp"; } | "$ROOT/build/omsci_navier_stokes_biot_savart_publish" > "$ROOT/paper/navier_stokes_biot_savart_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/asymmetric_bipartite_witt_collider.omp"; } | "$ROOT/build/omsci_asymmetric_bipartite_publish" > "$ROOT/paper/asymmetric_bipartite_witt_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/asymmetric_bipartite_witt_collider.omp"; } | "$ROOT/build/omsci_asymmetric_bipartite_publish" > "$ROOT/paper/asymmetric_bipartite_witt_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/asymmetric_bipartite_witt_collider.omp"; } | "$ROOT/build/omsci_asymmetric_bipartite_publish" > "$ROOT/paper/asymmetric_bipartite_witt_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/ramsey_circulant_paley_collider.omp"; } | "$ROOT/build/omsci_ramsey_circulant_publish" > "$ROOT/paper/ramsey_circulant_paley_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/ramsey_circulant_paley_collider.omp"; } | "$ROOT/build/omsci_ramsey_circulant_publish" > "$ROOT/paper/ramsey_circulant_paley_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/ramsey_circulant_paley_collider.omp"; } | "$ROOT/build/omsci_ramsey_circulant_publish" > "$ROOT/paper/ramsey_circulant_paley_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/golomb_sidon_ruler_collider.omp"; } | "$ROOT/build/omsci_golomb_sidon_publish" > "$ROOT/paper/golomb_sidon_ruler_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/golomb_sidon_ruler_collider.omp"; } | "$ROOT/build/omsci_golomb_sidon_publish" > "$ROOT/paper/golomb_sidon_ruler_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/golomb_sidon_ruler_collider.omp"; } | "$ROOT/build/omsci_golomb_sidon_publish" > "$ROOT/paper/golomb_sidon_ruler_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/hadamard_williamson_collider.omp"; } | "$ROOT/build/omsci_hadamard_williamson_publish" > "$ROOT/paper/hadamard_williamson_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/hadamard_williamson_collider.omp"; } | "$ROOT/build/omsci_hadamard_williamson_publish" > "$ROOT/paper/hadamard_williamson_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/hadamard_williamson_collider.omp"; } | "$ROOT/build/omsci_hadamard_williamson_publish" > "$ROOT/paper/hadamard_williamson_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/van_der_waerden_schur_collider.omp"; } | "$ROOT/build/omsci_vdw_schur_publish" > "$ROOT/paper/van_der_waerden_schur_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/van_der_waerden_schur_collider.omp"; } | "$ROOT/build/omsci_vdw_schur_publish" > "$ROOT/paper/van_der_waerden_schur_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/van_der_waerden_schur_collider.omp"; } | "$ROOT/build/omsci_vdw_schur_publish" > "$ROOT/paper/van_der_waerden_schur_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/collatz_2adic_parity_cycle_collider.omp"; } | "$ROOT/build/omsci_collatz_2adic_publish" > "$ROOT/paper/collatz_2adic_parity_cycle_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/collatz_2adic_parity_cycle_collider.omp"; } | "$ROOT/build/omsci_collatz_2adic_publish" > "$ROOT/paper/collatz_2adic_parity_cycle_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/collatz_2adic_parity_cycle_collider.omp"; } | "$ROOT/build/omsci_collatz_2adic_publish" > "$ROOT/paper/collatz_2adic_parity_cycle_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/abc_frey_szpiro_bsd_collider.omp"; } | "$ROOT/build/omsci_abc_frey_szpiro_bsd_collider_publish" > "$ROOT/paper/abc_frey_szpiro_bsd_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/abc_frey_szpiro_bsd_collider.omp"; } | "$ROOT/build/omsci_abc_frey_szpiro_bsd_collider_publish" > "$ROOT/paper/abc_frey_szpiro_bsd_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/abc_frey_szpiro_bsd_collider.omp"; } | "$ROOT/build/omsci_abc_frey_szpiro_bsd_collider_publish" > "$ROOT/paper/abc_frey_szpiro_bsd_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/pell_cf_class_number_collider.omp"; } | "$ROOT/build/omsci_pell_cf_publish" > "$ROOT/paper/pell_cf_class_number_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/pell_cf_class_number_collider.omp"; } | "$ROOT/build/omsci_pell_cf_publish" > "$ROOT/paper/pell_cf_class_number_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/pell_cf_class_number_collider.omp"; } | "$ROOT/build/omsci_pell_cf_publish" > "$ROOT/paper/pell_cf_class_number_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/mertens_chebyshev_prime_collider.omp"; } | "$ROOT/build/omsci_mertens_chebyshev_publish" > "$ROOT/paper/mertens_chebyshev_prime_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/mertens_chebyshev_prime_collider.omp"; } | "$ROOT/build/omsci_mertens_chebyshev_publish" > "$ROOT/paper/mertens_chebyshev_prime_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/mertens_chebyshev_prime_collider.omp"; } | "$ROOT/build/omsci_mertens_chebyshev_publish" > "$ROOT/paper/mertens_chebyshev_prime_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/waring_sums_of_powers_collider.omp"; } | "$ROOT/build/omsci_waring_sums_publish" > "$ROOT/paper/waring_sums_of_powers_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/waring_sums_of_powers_collider.omp"; } | "$ROOT/build/omsci_waring_sums_publish" > "$ROOT/paper/waring_sums_of_powers_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/waring_sums_of_powers_collider.omp"; } | "$ROOT/build/omsci_waring_sums_publish" > "$ROOT/paper/waring_sums_of_powers_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/partition_ramanujan_congruence_collider.omp"; } | "$ROOT/build/omsci_partition_ramanujan_publish" > "$ROOT/paper/partition_ramanujan_congruence_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/partition_ramanujan_congruence_collider.omp"; } | "$ROOT/build/omsci_partition_ramanujan_publish" > "$ROOT/paper/partition_ramanujan_congruence_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/partition_ramanujan_congruence_collider.omp"; } | "$ROOT/build/omsci_partition_ramanujan_publish" > "$ROOT/paper/partition_ramanujan_congruence_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/bsd_rank4_higher_derivatives.omp"; } | "$ROOT/build/omsci_bsd_rank4_higher_derivatives_publish" > "$ROOT/paper/bsd_rank4_higher_derivatives.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/bsd_rank4_higher_derivatives.omp"; } | "$ROOT/build/omsci_bsd_rank4_higher_derivatives_publish" > "$ROOT/paper/bsd_rank4_higher_derivatives.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/bsd_rank4_higher_derivatives.omp"; } | "$ROOT/build/omsci_bsd_rank4_higher_derivatives_publish" > "$ROOT/paper/bsd_rank4_higher_derivatives.cff"
{ printf 'TEX1'; cat "$ROOT/paper/discrete_quantum_tur_collider.omp"; } | "$ROOT/build/omsci_discrete_quantum_tur_collider_publish" > "$ROOT/paper/discrete_quantum_tur_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/discrete_quantum_tur_collider.omp"; } | "$ROOT/build/omsci_discrete_quantum_tur_collider_publish" > "$ROOT/paper/discrete_quantum_tur_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/discrete_quantum_tur_collider.omp"; } | "$ROOT/build/omsci_discrete_quantum_tur_collider_publish" > "$ROOT/paper/discrete_quantum_tur_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omega_million_uring_collider.omp"; } | "$ROOT/build/omsci_omega_million_uring_publish" > "$ROOT/paper/omega_million_uring_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omega_million_uring_collider.omp"; } | "$ROOT/build/omsci_omega_million_uring_publish" > "$ROOT/paper/omega_million_uring_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omega_million_uring_collider.omp"; } | "$ROOT/build/omsci_omega_million_uring_publish" > "$ROOT/paper/omega_million_uring_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/matmul_universal_lb.omp"; } | "$ROOT/build/omsci_matmul_universal_lb_publish" > "$ROOT/paper/matmul_universal_lb.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/matmul_universal_lb.omp"; } | "$ROOT/build/omsci_matmul_universal_lb_publish" > "$ROOT/paper/matmul_universal_lb.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/matmul_universal_lb.omp"; } | "$ROOT/build/omsci_matmul_universal_lb_publish" > "$ROOT/paper/matmul_universal_lb.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/hec_n6_seven_new_facet_orbits.omp"; } | "$ROOT/build/omsci_hec_n6_seven_new_facet_orbits_publish" > "$ROOT/paper/hec_n6_seven_new_facet_orbits.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/hec_n6_seven_new_facet_orbits.omp"; } | "$ROOT/build/omsci_hec_n6_seven_new_facet_orbits_publish" > "$ROOT/paper/hec_n6_seven_new_facet_orbits.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/hec_n6_seven_new_facet_orbits.omp"; } | "$ROOT/build/omsci_hec_n6_seven_new_facet_orbits_publish" > "$ROOT/paper/hec_n6_seven_new_facet_orbits.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/qec_stabilizer_world_records.omp"; } | "$ROOT/build/omsci_qec_stabilizer_world_records_publish" > "$ROOT/paper/qec_stabilizer_world_records.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/qec_stabilizer_world_records.omp"; } | "$ROOT/build/omsci_qec_stabilizer_world_records_publish" > "$ROOT/paper/qec_stabilizer_world_records.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/qec_stabilizer_world_records.omp"; } | "$ROOT/build/omsci_qec_stabilizer_world_records_publish" > "$ROOT/paper/qec_stabilizer_world_records.CITATION.cff"
{ printf 'TEX!'; cat "$ROOT/paper/matmul_dyadic_world_records.omp"; } | "$ROOT/build/omsci_matmul_dyadic_world_records_publish" > "$ROOT/paper/matmul_dyadic_world_records.tex"
{ printf 'ZEN!'; cat "$ROOT/paper/matmul_dyadic_world_records.omp"; } | "$ROOT/build/omsci_matmul_dyadic_world_records_publish" > "$ROOT/paper/matmul_dyadic_world_records.zenodo.json"
{ printf 'CFF!'; cat "$ROOT/paper/matmul_dyadic_world_records.omp"; } | "$ROOT/build/omsci_matmul_dyadic_world_records_publish" > "$ROOT/paper/matmul_dyadic_world_records.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/vpvnp_1pflop_collider.omp"; } | "$ROOT/build/omsci_vpvnp_1pflop_collider_publish" > "$ROOT/paper/vpvnp_1pflop_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/vpvnp_1pflop_collider.omp"; } | "$ROOT/build/omsci_vpvnp_1pflop_collider_publish" > "$ROOT/paper/vpvnp_1pflop_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/vpvnp_1pflop_collider.omp"; } | "$ROOT/build/omsci_vpvnp_1pflop_collider_publish" > "$ROOT/paper/vpvnp_1pflop_collider.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/vpvnp_frontier_extensions.omp"; } | "$ROOT/build/omsci_vpvnp_frontier_extensions_publish" > "$ROOT/paper/vpvnp_frontier_extensions.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/vpvnp_frontier_extensions.omp"; } | "$ROOT/build/omsci_vpvnp_frontier_extensions_publish" > "$ROOT/paper/vpvnp_frontier_extensions.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/vpvnp_frontier_extensions.omp"; } | "$ROOT/build/omsci_vpvnp_frontier_extensions_publish" > "$ROOT/paper/vpvnp_frontier_extensions.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/hec_n7_nine_new_facet_orbits.omp"; } | "$ROOT/build/omsci_hec_n7_nine_new_facet_orbits_publish" > "$ROOT/paper/hec_n7_nine_new_facet_orbits.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/hec_n7_nine_new_facet_orbits.omp"; } | "$ROOT/build/omsci_hec_n7_nine_new_facet_orbits_publish" > "$ROOT/paper/hec_n7_nine_new_facet_orbits.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/hec_n7_nine_new_facet_orbits.omp"; } | "$ROOT/build/omsci_hec_n7_nine_new_facet_orbits_publish" > "$ROOT/paper/hec_n7_nine_new_facet_orbits.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/substrate_intelligence_empirical_collider.omp"; } | "$ROOT/build/omsci_substrate_intelligence_empirical_publish" > "$ROOT/paper/substrate_intelligence_empirical_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/substrate_intelligence_empirical_collider.omp"; } | "$ROOT/build/omsci_substrate_intelligence_empirical_publish" > "$ROOT/paper/substrate_intelligence_empirical_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/substrate_intelligence_empirical_collider.omp"; } | "$ROOT/build/omsci_substrate_intelligence_empirical_publish" > "$ROOT/paper/substrate_intelligence_empirical_collider.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/vpvnp_borda_hilbert_frontier.omp"; } | "$ROOT/build/omsci_vpvnp_borda_hilbert_publish" > "$ROOT/paper/vpvnp_borda_hilbert_frontier.tex"
{ printf 'ZND1'; cat "$ROOT/paper/vpvnp_borda_hilbert_frontier.omp"; } | "$ROOT/build/omsci_vpvnp_borda_hilbert_publish" > "$ROOT/paper/vpvnp_borda_hilbert_frontier.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/vpvnp_borda_hilbert_frontier.omp"; } | "$ROOT/build/omsci_vpvnp_borda_hilbert_publish" > "$ROOT/paper/vpvnp_borda_hilbert_frontier.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/andw_nine_cwc_world_records.omp"; } | "$ROOT/build/omsci_andw_nine_cwc_world_records_publish" > "$ROOT/paper/andw_nine_cwc_world_records.tex"
{ printf 'ZND1'; cat "$ROOT/paper/andw_nine_cwc_world_records.omp"; } | "$ROOT/build/omsci_andw_nine_cwc_world_records_publish" > "$ROOT/paper/andw_nine_cwc_world_records.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/andw_nine_cwc_world_records.omp"; } | "$ROOT/build/omsci_andw_nine_cwc_world_records_publish" > "$ROOT/paper/andw_nine_cwc_world_records.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/ips_boolean_bridge.omp"; } | "$ROOT/build/omsci_ips_boolean_bridge_publish" > "$ROOT/paper/ips_boolean_bridge.tex"
{ printf 'ZND1'; cat "$ROOT/paper/ips_boolean_bridge.omp"; } | "$ROOT/build/omsci_ips_boolean_bridge_publish" > "$ROOT/paper/ips_boolean_bridge.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/ips_boolean_bridge.omp"; } | "$ROOT/build/omsci_ips_boolean_bridge_publish" > "$ROOT/paper/ips_boolean_bridge.cff"
{ printf 'TEX1'; cat "$ROOT/paper/neural_timeless_om2_code_decoder.omp"; } | "$ROOT/build/omsci_neural_timeless_decoder_publish" > "$ROOT/paper/neural_timeless_om2_code_decoder.tex"
{ printf 'ZND1'; cat "$ROOT/paper/neural_timeless_om2_code_decoder.omp"; } | "$ROOT/build/omsci_neural_timeless_decoder_publish" > "$ROOT/paper/neural_timeless_om2_code_decoder.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/neural_timeless_om2_code_decoder.omp"; } | "$ROOT/build/omsci_neural_timeless_decoder_publish" > "$ROOT/paper/neural_timeless_om2_code_decoder.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/valiant_rigidity_barriers.omp"; } | "$ROOT/build/omsci_valiant_rigidity_publish" > "$ROOT/paper/valiant_rigidity_barriers.tex"
{ printf 'ZND1'; cat "$ROOT/paper/valiant_rigidity_barriers.omp"; } | "$ROOT/build/omsci_valiant_rigidity_publish" > "$ROOT/paper/valiant_rigidity_barriers.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/valiant_rigidity_barriers.omp"; } | "$ROOT/build/omsci_valiant_rigidity_publish" > "$ROOT/paper/valiant_rigidity_barriers.cff"
{ printf 'TEX1'; cat "$ROOT/paper/cat0_metric_frontier.omp"; } | "$ROOT/build/omsci_cat0_mat_contraction_publish" > "$ROOT/paper/cat0_metric_frontier.tex"
{ printf 'ZND1'; cat "$ROOT/paper/cat0_metric_frontier.omp"; } | "$ROOT/build/omsci_cat0_mat_contraction_publish" > "$ROOT/paper/cat0_metric_frontier.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/cat0_metric_frontier.omp"; } | "$ROOT/build/omsci_cat0_mat_contraction_publish" > "$ROOT/paper/cat0_metric_frontier.cff"
{ printf 'TEX1'; cat "$ROOT/paper/riemann_jensen_debruijn_newman_collider.omp"; } | "$ROOT/build/omsci_riemann_jensen_dbn_publish" > "$ROOT/paper/riemann_jensen_debruijn_newman_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/riemann_jensen_debruijn_newman_collider.omp"; } | "$ROOT/build/omsci_riemann_jensen_dbn_publish" > "$ROOT/paper/riemann_jensen_debruijn_newman_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/riemann_jensen_debruijn_newman_collider.omp"; } | "$ROOT/build/omsci_riemann_jensen_dbn_publish" > "$ROOT/paper/riemann_jensen_debruijn_newman_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/smolensky_williams_ac0p.omp"; } | "$ROOT/build/omsci_smolensky_williams_publish" > "$ROOT/paper/smolensky_williams_ac0p.tex"
{ printf 'ZND1'; cat "$ROOT/paper/smolensky_williams_ac0p.omp"; } | "$ROOT/build/omsci_smolensky_williams_publish" > "$ROOT/paper/smolensky_williams_ac0p.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/smolensky_williams_ac0p.omp"; } | "$ROOT/build/omsci_smolensky_williams_publish" > "$ROOT/paper/smolensky_williams_ac0p.cff"
{ printf 'TEX1'; cat "$ROOT/paper/yang_mills_crossover_canyon_collider.omp"; } | "$ROOT/build/omsci_yang_mills_canyon_publish" > "$ROOT/paper/yang_mills_crossover_canyon_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/yang_mills_crossover_canyon_collider.omp"; } | "$ROOT/build/omsci_yang_mills_canyon_publish" > "$ROOT/paper/yang_mills_crossover_canyon_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/yang_mills_crossover_canyon_collider.omp"; } | "$ROOT/build/omsci_yang_mills_canyon_publish" > "$ROOT/paper/yang_mills_crossover_canyon_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/hec_n8_five_new_facet_orbits.omp"; } | "$ROOT/build/omsci_hec_n8_five_new_facet_orbits_publish" > "$ROOT/paper/hec_n8_five_new_facet_orbits.tex"
{ printf 'ZND1'; cat "$ROOT/paper/hec_n8_five_new_facet_orbits.omp"; } | "$ROOT/build/omsci_hec_n8_five_new_facet_orbits_publish" > "$ROOT/paper/hec_n8_five_new_facet_orbits.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/hec_n8_five_new_facet_orbits.omp"; } | "$ROOT/build/omsci_hec_n8_five_new_facet_orbits_publish" > "$ROOT/paper/hec_n8_five_new_facet_orbits.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/flag_k7_matrix_lifting.omp"; } | "$ROOT/build/omsci_flag_k7_matrix_lifting_publish" > "$ROOT/paper/flag_k7_matrix_lifting.tex"
{ printf 'ZND1'; cat "$ROOT/paper/flag_k7_matrix_lifting.omp"; } | "$ROOT/build/omsci_flag_k7_matrix_lifting_publish" > "$ROOT/paper/flag_k7_matrix_lifting.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/flag_k7_matrix_lifting.omp"; } | "$ROOT/build/omsci_flag_k7_matrix_lifting_publish" > "$ROOT/paper/flag_k7_matrix_lifting.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/navier_stokes_dyadic_bkm_collider.omp"; } | "$ROOT/build/omsci_navier_stokes_dyadic_bkm_publish" > "$ROOT/paper/navier_stokes_dyadic_bkm_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/navier_stokes_dyadic_bkm_collider.omp"; } | "$ROOT/build/omsci_navier_stokes_dyadic_bkm_publish" > "$ROOT/paper/navier_stokes_dyadic_bkm_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/navier_stokes_dyadic_bkm_collider.omp"; } | "$ROOT/build/omsci_navier_stokes_dyadic_bkm_publish" > "$ROOT/paper/navier_stokes_dyadic_bkm_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/yang_mills_su3_mass_gap_collider.omp"; } | "$ROOT/build/omsci_yang_mills_su3_publish" > "$ROOT/paper/yang_mills_su3_mass_gap_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/yang_mills_su3_mass_gap_collider.omp"; } | "$ROOT/build/omsci_yang_mills_su3_publish" > "$ROOT/paper/yang_mills_su3_mass_gap_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/yang_mills_su3_mass_gap_collider.omp"; } | "$ROOT/build/omsci_yang_mills_su3_publish" > "$ROOT/paper/yang_mills_su3_mass_gap_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/gct_kronecker_spd_collider.omp"; } | "$ROOT/build/omsci_gct_kronecker_spd_publish" > "$ROOT/paper/gct_kronecker_spd_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/gct_kronecker_spd_collider.omp"; } | "$ROOT/build/omsci_gct_kronecker_spd_publish" > "$ROOT/paper/gct_kronecker_spd_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/gct_kronecker_spd_collider.omp"; } | "$ROOT/build/omsci_gct_kronecker_spd_publish" > "$ROOT/paper/gct_kronecker_spd_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/bsd_higher_rank_regulator_collider.omp"; } | "$ROOT/build/omsci_bsd_higher_rank_publish" > "$ROOT/paper/bsd_higher_rank_regulator_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/bsd_higher_rank_regulator_collider.omp"; } | "$ROOT/build/omsci_bsd_higher_rank_publish" > "$ROOT/paper/bsd_higher_rank_regulator_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/bsd_higher_rank_regulator_collider.omp"; } | "$ROOT/build/omsci_bsd_higher_rank_publish" > "$ROOT/paper/bsd_higher_rank_regulator_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.omp"; } | "$ROOT/build/omsci_yang_mills_rg_transfer_publish" > "$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.omp"; } | "$ROOT/build/omsci_yang_mills_rg_transfer_publish" > "$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.omp"; } | "$ROOT/build/omsci_yang_mills_rg_transfer_publish" > "$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/monotone_kw_razborov_tardos_collider.omp"; } | "$ROOT/build/omsci_monotone_kw_razborov_tardos_publish" > "$ROOT/paper/monotone_kw_razborov_tardos_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/monotone_kw_razborov_tardos_collider.omp"; } | "$ROOT/build/omsci_monotone_kw_razborov_tardos_publish" > "$ROOT/paper/monotone_kw_razborov_tardos_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/monotone_kw_razborov_tardos_collider.omp"; } | "$ROOT/build/omsci_monotone_kw_razborov_tardos_publish" > "$ROOT/paper/monotone_kw_razborov_tardos_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/autocorr_sidon_sector_sdp.omp"; } | "$ROOT/build/omsci_autocorr_sidon_sdp_publish" > "$ROOT/paper/autocorr_sidon_sector_sdp.tex"
{ printf 'ZND1'; cat "$ROOT/paper/autocorr_sidon_sector_sdp.omp"; } | "$ROOT/build/omsci_autocorr_sidon_sdp_publish" > "$ROOT/paper/autocorr_sidon_sector_sdp.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/autocorr_sidon_sector_sdp.omp"; } | "$ROOT/build/omsci_autocorr_sidon_sdp_publish" > "$ROOT/paper/autocorr_sidon_sector_sdp.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/hodge_algebraic_cycles_collider.omp"; } | "$ROOT/build/omsci_hodge_algebraic_cycles_publish" > "$ROOT/paper/hodge_algebraic_cycles_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/hodge_algebraic_cycles_collider.omp"; } | "$ROOT/build/omsci_hodge_algebraic_cycles_publish" > "$ROOT/paper/hodge_algebraic_cycles_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/hodge_algebraic_cycles_collider.omp"; } | "$ROOT/build/omsci_hodge_algebraic_cycles_publish" > "$ROOT/paper/hodge_algebraic_cycles_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.omp"; } | "$ROOT/build/omsci_yang_mills_uv_af_publish" > "$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.omp"; } | "$ROOT/build/omsci_yang_mills_uv_af_publish" > "$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.omp"; } | "$ROOT/build/omsci_yang_mills_uv_af_publish" > "$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.omp"; } | "$ROOT/build/omsci_pvsnp_algebrization_mcsp_publish" > "$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.omp"; } | "$ROOT/build/omsci_pvsnp_algebrization_mcsp_publish" > "$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.omp"; } | "$ROOT/build/omsci_pvsnp_algebrization_mcsp_publish" > "$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.omp"; } | "$ROOT/build/omsci_abc_szpiro_ramanujan_publish" > "$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.omp"; } | "$ROOT/build/omsci_abc_szpiro_ramanujan_publish" > "$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.omp"; } | "$ROOT/build/omsci_abc_szpiro_ramanujan_publish" > "$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.omp"; } | "$ROOT/build/omsci_pvsnp_proof_complexity_tfnp_publish" > "$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.omp"; } | "$ROOT/build/omsci_pvsnp_proof_complexity_tfnp_publish" > "$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.omp"; } | "$ROOT/build/omsci_pvsnp_proof_complexity_tfnp_publish" > "$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/collatz_syracuse_steiner_cycle_collider.omp"; } | "$ROOT/build/omsci_collatz_syracuse_steiner_publish" > "$ROOT/paper/collatz_syracuse_steiner_cycle_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/collatz_syracuse_steiner_cycle_collider.omp"; } | "$ROOT/build/omsci_collatz_syracuse_steiner_publish" > "$ROOT/paper/collatz_syracuse_steiner_cycle_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/collatz_syracuse_steiner_cycle_collider.omp"; } | "$ROOT/build/omsci_collatz_syracuse_steiner_publish" > "$ROOT/paper/collatz_syracuse_steiner_cycle_collider.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.omp"; } | "$ROOT/build/omsci_yang_mills_bpst_publish" > "$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.tex"
{ printf 'ZND1'; cat "$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.omp"; } | "$ROOT/build/omsci_yang_mills_bpst_publish" > "$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.omp"; } | "$ROOT/build/omsci_yang_mills_bpst_publish" > "$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.cff"
{ printf 'T'; cat "$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.omp"; } | "$ROOT/build/omsci_matmul_tensor_rank_lb_publish" > "$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.tex"
{ printf 'Z'; cat "$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.omp"; } | "$ROOT/build/omsci_matmul_tensor_rank_lb_publish" > "$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.zenodo.json"
{ printf 'C'; cat "$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.omp"; } | "$ROOT/build/omsci_matmul_tensor_rank_lb_publish" > "$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.cff"
{ printf 'TEX1'; cat "$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp"; } | "$ROOT/build/omsci_yang_mills_closed_surface_publish" > "$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.tex"
{ printf 'ZND1'; cat "$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp"; } | "$ROOT/build/omsci_yang_mills_closed_surface_publish" > "$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp"; } | "$ROOT/build/omsci_yang_mills_closed_surface_publish" > "$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.cff"
{ printf 'TEX1'; cat "$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.omp"; } | "$ROOT/build/omsci_riemann_jensen_d456_publish" > "$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.tex"
{ printf 'ZND1'; cat "$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.omp"; } | "$ROOT/build/omsci_riemann_jensen_d456_publish" > "$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.omp"; } | "$ROOT/build/omsci_riemann_jensen_d456_publish" > "$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.cff"
{ printf 'TEX1'; cat "$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp"; } | "$ROOT/build/omsci_yang_mills_su3_closed_surface_publish" > "$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.tex"
{ printf 'ZND1'; cat "$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp"; } | "$ROOT/build/omsci_yang_mills_su3_closed_surface_publish" > "$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp"; } | "$ROOT/build/omsci_yang_mills_su3_closed_surface_publish" > "$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.cff"
{ printf 'TEX1'; cat "$ROOT/paper/navier_stokes_high_shell_blowup_cert.omp"; } | "$ROOT/build/omsci_ns_high_shell_publish" > "$ROOT/paper/navier_stokes_high_shell_blowup_cert.tex"
{ printf 'ZND1'; cat "$ROOT/paper/navier_stokes_high_shell_blowup_cert.omp"; } | "$ROOT/build/omsci_ns_high_shell_publish" > "$ROOT/paper/navier_stokes_high_shell_blowup_cert.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/navier_stokes_high_shell_blowup_cert.omp"; } | "$ROOT/build/omsci_ns_high_shell_publish" > "$ROOT/paper/navier_stokes_high_shell_blowup_cert.cff"
{ printf 'T'; cat "$ROOT/paper/boolean_multiplicative_complexity_exact_cert.omp"; } | "$ROOT/build/omsci_bmc_exact_cert_publish" > "$ROOT/paper/boolean_multiplicative_complexity_exact_cert.tex"
{ printf 'Z'; cat "$ROOT/paper/boolean_multiplicative_complexity_exact_cert.omp"; } | "$ROOT/build/omsci_bmc_exact_cert_publish" > "$ROOT/paper/boolean_multiplicative_complexity_exact_cert.zenodo.json"
{ printf 'C'; cat "$ROOT/paper/boolean_multiplicative_complexity_exact_cert.omp"; } | "$ROOT/build/omsci_bmc_exact_cert_publish" > "$ROOT/paper/boolean_multiplicative_complexity_exact_cert.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omega_singularity_fabric.omp"; } | "$ROOT/build/omsci_omega_singularity_fabric_publish" > "$ROOT/paper/omega_singularity_fabric.tex"
{ printf 'ZND1'; cat "$ROOT/paper/omega_singularity_fabric.omp"; } | "$ROOT/build/omsci_omega_singularity_fabric_publish" > "$ROOT/paper/omega_singularity_fabric.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omega_singularity_fabric.omp"; } | "$ROOT/build/omsci_omega_singularity_fabric_publish" > "$ROOT/paper/omega_singularity_fabric.cff"
{ printf 'TEX1'; cat "$ROOT/paper/trillion_droid_om2_fabric.omp"; } | "$ROOT/build/omsci_trillion_droid_om2_fabric_publish" > "$ROOT/paper/trillion_droid_om2_fabric.tex"
{ printf 'ZND1'; cat "$ROOT/paper/trillion_droid_om2_fabric.omp"; } | "$ROOT/build/omsci_trillion_droid_om2_fabric_publish" > "$ROOT/paper/trillion_droid_om2_fabric.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/trillion_droid_om2_fabric.omp"; } | "$ROOT/build/omsci_trillion_droid_om2_fabric_publish" > "$ROOT/paper/trillion_droid_om2_fabric.cff"
{ printf 'TEX1'; cat "$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.omp"; } | "$ROOT/build/omsci_hec_n8_deep_frontier_publish" > "$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.tex"
{ printf 'ZND1'; cat "$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.omp"; } | "$ROOT/build/omsci_hec_n8_deep_frontier_publish" > "$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.omp"; } | "$ROOT/build/omsci_hec_n8_deep_frontier_publish" > "$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/hec_n9_first_orbits.omp"; } | "$ROOT/build/omsci_hec_n9_first_orbits_publish" > "$ROOT/paper/hec_n9_first_orbits.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/hec_n9_first_orbits.omp"; } | "$ROOT/build/omsci_hec_n9_first_orbits_publish" > "$ROOT/paper/hec_n9_first_orbits.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/hec_n9_first_orbits.omp"; } | "$ROOT/build/omsci_hec_n9_first_orbits_publish" > "$ROOT/paper/hec_n9_first_orbits.cff"
{ printf 'TEX1'; cat "$ROOT/paper/fmm_zt_additions_collider.omp"; } | "$ROOT/build/omsci_fmm_zt_additions_collider_publish" > "$ROOT/paper/fmm_zt_additions_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/fmm_zt_additions_collider.omp"; } | "$ROOT/build/omsci_fmm_zt_additions_collider_publish" > "$ROOT/paper/fmm_zt_additions_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/fmm_zt_additions_collider.omp"; } | "$ROOT/build/omsci_fmm_zt_additions_collider_publish" > "$ROOT/paper/fmm_zt_additions_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/brouwer_cwc_d12_world_records.omp"; } | "$ROOT/build/omsci_brouwer_cwc_d12_world_records_publish" > "$ROOT/paper/brouwer_cwc_d12_world_records.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/brouwer_cwc_d12_world_records.omp"; } | "$ROOT/build/omsci_brouwer_cwc_d12_world_records_publish" > "$ROOT/paper/brouwer_cwc_d12_world_records.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/brouwer_cwc_d12_world_records.omp"; } | "$ROOT/build/omsci_brouwer_cwc_d12_world_records_publish" > "$ROOT/paper/brouwer_cwc_d12_world_records.cff"
{ printf 'TEX1'; cat "$ROOT/paper/signed_difference_sets_29_world_records.omp"; } | "$ROOT/build/omsci_signed_difference_sets_29_world_records_publish" > "$ROOT/paper/signed_difference_sets_29_world_records.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/signed_difference_sets_29_world_records.omp"; } | "$ROOT/build/omsci_signed_difference_sets_29_world_records_publish" > "$ROOT/paper/signed_difference_sets_29_world_records.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/signed_difference_sets_29_world_records.omp"; } | "$ROOT/build/omsci_signed_difference_sets_29_world_records_publish" > "$ROOT/paper/signed_difference_sets_29_world_records.cff"
{ printf 'TEX1'; cat "$ROOT/paper/fmm_zt_additions_wave2_collider.omp"; } | "$ROOT/build/omsci_fmm_zt_additions_wave2_collider_publish" > "$ROOT/paper/fmm_zt_additions_wave2_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/fmm_zt_additions_wave2_collider.omp"; } | "$ROOT/build/omsci_fmm_zt_additions_wave2_collider_publish" > "$ROOT/paper/fmm_zt_additions_wave2_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/fmm_zt_additions_wave2_collider.omp"; } | "$ROOT/build/omsci_fmm_zt_additions_wave2_collider_publish" > "$ROOT/paper/fmm_zt_additions_wave2_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omzk01_goldilocks_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk01_goldilocks_fp2_stark_publish" > "$ROOT/paper/omzk01_goldilocks_fp2_stark.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omzk01_goldilocks_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk01_goldilocks_fp2_stark_publish" > "$ROOT/paper/omzk01_goldilocks_fp2_stark.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omzk01_goldilocks_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk01_goldilocks_fp2_stark_publish" > "$ROOT/paper/omzk01_goldilocks_fp2_stark.cff"
{ printf 'TEX1'; cat "$ROOT/paper/labs_17_world_records_n228_268.omp"; } | "$ROOT/build/omsci_labs_17_world_records_n228_268_publish" > "$ROOT/paper/labs_17_world_records_n228_268.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/labs_17_world_records_n228_268.omp"; } | "$ROOT/build/omsci_labs_17_world_records_n228_268_publish" > "$ROOT/paper/labs_17_world_records_n228_268.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/labs_17_world_records_n228_268.omp"; } | "$ROOT/build/omsci_labs_17_world_records_n228_268_publish" > "$ROOT/paper/labs_17_world_records_n228_268.cff"
{ printf 'TEX1'; cat "$ROOT/paper/labs_16_world_records_n270_300.omp"; } | "$ROOT/build/omsci_labs_16_world_records_n270_300_publish" > "$ROOT/paper/labs_16_world_records_n270_300.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/labs_16_world_records_n270_300.omp"; } | "$ROOT/build/omsci_labs_16_world_records_n270_300_publish" > "$ROOT/paper/labs_16_world_records_n270_300.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/labs_16_world_records_n270_300.omp"; } | "$ROOT/build/omsci_labs_16_world_records_n270_300_publish" > "$ROOT/paper/labs_16_world_records_n270_300.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.omp"; } | "$ROOT/build/omsci_omfhe01_rlwe_bfv_n4096_depth2_publish" > "$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.omp"; } | "$ROOT/build/omsci_omfhe01_rlwe_bfv_n4096_depth2_publish" > "$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.omp"; } | "$ROOT/build/omsci_omfhe01_rlwe_bfv_n4096_depth2_publish" > "$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.cff"
{ printf 'TEX1'; cat "$ROOT/paper/butson_hadamard_bh46_bh74_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh46_bh74_6_publish" > "$ROOT/paper/butson_hadamard_bh46_bh74_6.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/butson_hadamard_bh46_bh74_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh46_bh74_6_publish" > "$ROOT/paper/butson_hadamard_bh46_bh74_6.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/butson_hadamard_bh46_bh74_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh46_bh74_6_publish" > "$ROOT/paper/butson_hadamard_bh46_bh74_6.cff"
{ printf 'TEX1'; cat "$ROOT/paper/labs_14_world_records_n318_391.omp"; } | "$ROOT/build/omsci_labs_14_world_records_n318_391_publish" > "$ROOT/paper/labs_14_world_records_n318_391.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/labs_14_world_records_n318_391.omp"; } | "$ROOT/build/omsci_labs_14_world_records_n318_391_publish" > "$ROOT/paper/labs_14_world_records_n318_391.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/labs_14_world_records_n318_391.omp"; } | "$ROOT/build/omsci_labs_14_world_records_n318_391_publish" > "$ROOT/paper/labs_14_world_records_n318_391.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.omp"; } | "$ROOT/build/omsci_omfhe02_rlwe_bfv_n8192_depth4_publish" > "$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.omp"; } | "$ROOT/build/omsci_omfhe02_rlwe_bfv_n8192_depth4_publish" > "$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.omp"; } | "$ROOT/build/omsci_omfhe02_rlwe_bfv_n8192_depth4_publish" > "$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.cff"
{ printf 'TEX1'; cat "$ROOT/paper/labs_10_world_records_n204_537.omp"; } | "$ROOT/build/omsci_labs_10_world_records_n204_537_publish" > "$ROOT/paper/labs_10_world_records_n204_537.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/labs_10_world_records_n204_537.omp"; } | "$ROOT/build/omsci_labs_10_world_records_n204_537_publish" > "$ROOT/paper/labs_10_world_records_n204_537.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/labs_10_world_records_n204_537.omp"; } | "$ROOT/build/omsci_labs_10_world_records_n204_537_publish" > "$ROOT/paper/labs_10_world_records_n204_537.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omzk03_labs234_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk03_labs234_fp2_stark_publish" > "$ROOT/paper/omzk03_labs234_fp2_stark.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omzk03_labs234_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk03_labs234_fp2_stark_publish" > "$ROOT/paper/omzk03_labs234_fp2_stark.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omzk03_labs234_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk03_labs234_fp2_stark_publish" > "$ROOT/paper/omzk03_labs234_fp2_stark.cff"
{ printf 'TEX1'; cat "$ROOT/paper/butson_hadamard_bh122_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh122_6_publish" > "$ROOT/paper/butson_hadamard_bh122_6.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/butson_hadamard_bh122_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh122_6_publish" > "$ROOT/paper/butson_hadamard_bh122_6.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/butson_hadamard_bh122_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh122_6_publish" > "$ROOT/paper/butson_hadamard_bh122_6.cff"
{ printf 'TEX1'; cat "$ROOT/paper/labs_8_world_records_n235_442.omp"; } | "$ROOT/build/omsci_labs_8_world_records_n235_442_publish" > "$ROOT/paper/labs_8_world_records_n235_442.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/labs_8_world_records_n235_442.omp"; } | "$ROOT/build/omsci_labs_8_world_records_n235_442_publish" > "$ROOT/paper/labs_8_world_records_n235_442.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/labs_8_world_records_n235_442.omp"; } | "$ROOT/build/omsci_labs_8_world_records_n235_442_publish" > "$ROOT/paper/labs_8_world_records_n235_442.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omzk04_bh46_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk04_bh46_fp2_stark_publish" > "$ROOT/paper/omzk04_bh46_fp2_stark.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omzk04_bh46_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk04_bh46_fp2_stark_publish" > "$ROOT/paper/omzk04_bh46_fp2_stark.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omzk04_bh46_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk04_bh46_fp2_stark_publish" > "$ROOT/paper/omzk04_bh46_fp2_stark.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omfhe03_labs235_depth2_bfv.omp"; } | "$ROOT/build/omsci_omfhe03_labs235_depth2_bfv_publish" > "$ROOT/paper/omfhe03_labs235_depth2_bfv.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omfhe03_labs235_depth2_bfv.omp"; } | "$ROOT/build/omsci_omfhe03_labs235_depth2_bfv_publish" > "$ROOT/paper/omfhe03_labs235_depth2_bfv.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omfhe03_labs235_depth2_bfv.omp"; } | "$ROOT/build/omsci_omfhe03_labs235_depth2_bfv_publish" > "$ROOT/paper/omfhe03_labs235_depth2_bfv.cff"
{ printf 'TEX1'; cat "$ROOT/paper/can_ca333_t4_k24_v3_world_record.omp"; } | "$ROOT/build/omsci_can_ca333_t4_k24_v3_world_record_publish" > "$ROOT/paper/can_ca333_t4_k24_v3_world_record.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/can_ca333_t4_k24_v3_world_record.omp"; } | "$ROOT/build/omsci_can_ca333_t4_k24_v3_world_record_publish" > "$ROOT/paper/can_ca333_t4_k24_v3_world_record.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/can_ca333_t4_k24_v3_world_record.omp"; } | "$ROOT/build/omsci_can_ca333_t4_k24_v3_world_record_publish" > "$ROOT/paper/can_ca333_t4_k24_v3_world_record.cff"
{ printf 'TEX1'; cat "$ROOT/paper/labs_7_world_records_n528_586.omp"; } | "$ROOT/build/omsci_labs_7_world_records_n528_586_publish" > "$ROOT/paper/labs_7_world_records_n528_586.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/labs_7_world_records_n528_586.omp"; } | "$ROOT/build/omsci_labs_7_world_records_n528_586_publish" > "$ROOT/paper/labs_7_world_records_n528_586.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/labs_7_world_records_n528_586.omp"; } | "$ROOT/build/omsci_labs_7_world_records_n528_586_publish" > "$ROOT/paper/labs_7_world_records_n528_586.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omzk05_bh122_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk05_bh122_fp2_stark_publish" > "$ROOT/paper/omzk05_bh122_fp2_stark.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omzk05_bh122_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk05_bh122_fp2_stark_publish" > "$ROOT/paper/omzk05_bh122_fp2_stark.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omzk05_bh122_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk05_bh122_fp2_stark_publish" > "$ROOT/paper/omzk05_bh122_fp2_stark.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omzk06_can333_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk06_can333_fp2_stark_publish" > "$ROOT/paper/omzk06_can333_fp2_stark.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omzk06_can333_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk06_can333_fp2_stark_publish" > "$ROOT/paper/omzk06_can333_fp2_stark.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omzk06_can333_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk06_can333_fp2_stark_publish" > "$ROOT/paper/omzk06_can333_fp2_stark.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.omp"; } | "$ROOT/build/omsci_omfhe04_rlwe_bfv_n16384_depth6_publish" > "$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.omp"; } | "$ROOT/build/omsci_omfhe04_rlwe_bfv_n16384_depth6_publish" > "$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.omp"; } | "$ROOT/build/omsci_omfhe04_rlwe_bfv_n16384_depth6_publish" > "$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.cff"
{ printf 'TEX1'; cat "$ROOT/paper/butson_hadamard_bh202_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh202_6_publish" > "$ROOT/paper/butson_hadamard_bh202_6.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/butson_hadamard_bh202_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh202_6_publish" > "$ROOT/paper/butson_hadamard_bh202_6.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/butson_hadamard_bh202_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh202_6_publish" > "$ROOT/paper/butson_hadamard_bh202_6.cff"
{ printf 'TEX1'; cat "$ROOT/paper/butson_hadamard_bh110_bh146_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh110_bh146_6_publish" > "$ROOT/paper/butson_hadamard_bh110_bh146_6.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/butson_hadamard_bh110_bh146_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh110_bh146_6_publish" > "$ROOT/paper/butson_hadamard_bh110_bh146_6.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/butson_hadamard_bh110_bh146_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh110_bh146_6_publish" > "$ROOT/paper/butson_hadamard_bh110_bh146_6.cff"
{ printf 'TEX1'; cat "$ROOT/paper/can_ca270_t4_k18_v3_world_record.omp"; } | "$ROOT/build/omsci_can_ca270_t4_k18_v3_world_record_publish" > "$ROOT/paper/can_ca270_t4_k18_v3_world_record.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/can_ca270_t4_k18_v3_world_record.omp"; } | "$ROOT/build/omsci_can_ca270_t4_k18_v3_world_record_publish" > "$ROOT/paper/can_ca270_t4_k18_v3_world_record.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/can_ca270_t4_k18_v3_world_record.omp"; } | "$ROOT/build/omsci_can_ca270_t4_k18_v3_world_record_publish" > "$ROOT/paper/can_ca270_t4_k18_v3_world_record.cff"
{ printf 'TEX1'; cat "$ROOT/paper/omzk07_labs586_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk07_labs586_fp2_stark_publish" > "$ROOT/paper/omzk07_labs586_fp2_stark.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omzk07_labs586_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk07_labs586_fp2_stark_publish" > "$ROOT/paper/omzk07_labs586_fp2_stark.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omzk07_labs586_fp2_stark.omp"; } | "$ROOT/build/omsci_omzk07_labs586_fp2_stark_publish" > "$ROOT/paper/omzk07_labs586_fp2_stark.cff"
{ printf 'TEX1'; cat "$ROOT/paper/wormhole_world_network.omp"; } | "$ROOT/build/omsci_wormhole_world_network_publish" > "$ROOT/paper/wormhole_world_network.tex"
{ printf 'ZND1'; cat "$ROOT/paper/wormhole_world_network.omp"; } | "$ROOT/build/omsci_wormhole_world_network_publish" > "$ROOT/paper/wormhole_world_network.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/wormhole_world_network.omp"; } | "$ROOT/build/omsci_wormhole_world_network_publish" > "$ROOT/paper/wormhole_world_network.cff"
{ printf 'TEX1'; cat "$ROOT/paper/wormhole_cross_isa_dag.omp"; } | "$ROOT/build/omsci_wormhole_cross_isa_dag_publish" > "$ROOT/paper/wormhole_cross_isa_dag.tex"
{ printf 'ZND1'; cat "$ROOT/paper/wormhole_cross_isa_dag.omp"; } | "$ROOT/build/omsci_wormhole_cross_isa_dag_publish" > "$ROOT/paper/wormhole_cross_isa_dag.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/wormhole_cross_isa_dag.omp"; } | "$ROOT/build/omsci_wormhole_cross_isa_dag_publish" > "$ROOT/paper/wormhole_cross_isa_dag.cff"
{ printf 'TEX1'; cat "$ROOT/paper/wormhole_zk_fhe_world.omp"; } | "$ROOT/build/omsci_wormhole_zk_fhe_world_publish" > "$ROOT/paper/wormhole_zk_fhe_world.tex"
{ printf 'ZND1'; cat "$ROOT/paper/wormhole_zk_fhe_world.omp"; } | "$ROOT/build/omsci_wormhole_zk_fhe_world_publish" > "$ROOT/paper/wormhole_zk_fhe_world.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/wormhole_zk_fhe_world.omp"; } | "$ROOT/build/omsci_wormhole_zk_fhe_world_publish" > "$ROOT/paper/wormhole_zk_fhe_world.cff"
{ printf 'TEX1'; cat "$ROOT/paper/butson_hadamard_bh190_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh190_6_publish" > "$ROOT/paper/butson_hadamard_bh190_6.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/butson_hadamard_bh190_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh190_6_publish" > "$ROOT/paper/butson_hadamard_bh190_6.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/butson_hadamard_bh190_6.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh190_6_publish" > "$ROOT/paper/butson_hadamard_bh190_6.cff"
{ printf 'TEX1'; cat "$ROOT/paper/can_ca887_t4_k23_v4_world_record.omp"; } | "$ROOT/build/omsci_can_ca887_t4_k23_v4_world_record_publish" > "$ROOT/paper/can_ca887_t4_k23_v4_world_record.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/can_ca887_t4_k23_v4_world_record.omp"; } | "$ROOT/build/omsci_can_ca887_t4_k23_v4_world_record_publish" > "$ROOT/paper/can_ca887_t4_k23_v4_world_record.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/can_ca887_t4_k23_v4_world_record.omp"; } | "$ROOT/build/omsci_can_ca887_t4_k23_v4_world_record_publish" > "$ROOT/paper/can_ca887_t4_k23_v4_world_record.cff"
{ printf 'TEX1'; cat "$ROOT/paper/labs_high_merit_n225_n226_world_records.omp"; } | "$ROOT/build/omsci_labs_high_merit_n225_n226_world_records_publish" > "$ROOT/paper/labs_high_merit_n225_n226_world_records.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/labs_high_merit_n225_n226_world_records.omp"; } | "$ROOT/build/omsci_labs_high_merit_n225_n226_world_records_publish" > "$ROOT/paper/labs_high_merit_n225_n226_world_records.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/labs_high_merit_n225_n226_world_records.omp"; } | "$ROOT/build/omsci_labs_high_merit_n225_n226_world_records_publish" > "$ROOT/paper/labs_high_merit_n225_n226_world_records.cff"
{ printf 'TEX1'; cat "$ROOT/paper/qls_six_maxcard_nonclassical_46_202.omp"; } | "$ROOT/build/omsci_qls_six_maxcard_nonclassical_46_202_publish" > "$ROOT/paper/qls_six_maxcard_nonclassical_46_202.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/qls_six_maxcard_nonclassical_46_202.omp"; } | "$ROOT/build/omsci_qls_six_maxcard_nonclassical_46_202_publish" > "$ROOT/paper/qls_six_maxcard_nonclassical_46_202.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/qls_six_maxcard_nonclassical_46_202.omp"; } | "$ROOT/build/omsci_qls_six_maxcard_nonclassical_46_202_publish" > "$ROOT/paper/qls_six_maxcard_nonclassical_46_202.cff"
{ printf 'TEX1'; cat "$ROOT/paper/labs_n108_n118_direct_beats.omp"; } | "$ROOT/build/omsci_labs_n108_n118_direct_beats_publish" > "$ROOT/paper/labs_n108_n118_direct_beats.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/labs_n108_n118_direct_beats.omp"; } | "$ROOT/build/omsci_labs_n108_n118_direct_beats_publish" > "$ROOT/paper/labs_n108_n118_direct_beats.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/labs_n108_n118_direct_beats.omp"; } | "$ROOT/build/omsci_labs_n108_n118_direct_beats_publish" > "$ROOT/paper/labs_n108_n118_direct_beats.cff"
{ printf 'TEX1'; cat "$ROOT/paper/butson_hadamard_bh242_6_nonkronecker.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh242_6_nonkronecker_publish" > "$ROOT/paper/butson_hadamard_bh242_6_nonkronecker.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/butson_hadamard_bh242_6_nonkronecker.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh242_6_nonkronecker_publish" > "$ROOT/paper/butson_hadamard_bh242_6_nonkronecker.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/butson_hadamard_bh242_6_nonkronecker.omp"; } | "$ROOT/build/omsci_butson_hadamard_bh242_6_nonkronecker_publish" > "$ROOT/paper/butson_hadamard_bh242_6_nonkronecker.cff"
{ printf 'TEX1'; cat "$ROOT/paper/qecc_252_228_5_and_general_bh_qls_laws.omp"; } | "$ROOT/build/omsci_qecc_252_228_5_and_general_bh_qls_laws_publish" > "$ROOT/paper/qecc_252_228_5_and_general_bh_qls_laws.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/qecc_252_228_5_and_general_bh_qls_laws.omp"; } | "$ROOT/build/omsci_qecc_252_228_5_and_general_bh_qls_laws_publish" > "$ROOT/paper/qecc_252_228_5_and_general_bh_qls_laws.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/qecc_252_228_5_and_general_bh_qls_laws.omp"; } | "$ROOT/build/omsci_qecc_252_228_5_and_general_bh_qls_laws_publish" > "$ROOT/paper/qecc_252_228_5_and_general_bh_qls_laws.cff"
{ printf 'TEX1'; cat "$ROOT/paper/pte10_eisenstein_ideal_world_record.omp"; } | "$ROOT/build/omsci_pte10_eisenstein_ideal_world_record_publish" > "$ROOT/paper/pte10_eisenstein_ideal_world_record.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/pte10_eisenstein_ideal_world_record.omp"; } | "$ROOT/build/omsci_pte10_eisenstein_ideal_world_record_publish" > "$ROOT/paper/pte10_eisenstein_ideal_world_record.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/pte10_eisenstein_ideal_world_record.omp"; } | "$ROOT/build/omsci_pte10_eisenstein_ideal_world_record_publish" > "$ROOT/paper/pte10_eisenstein_ideal_world_record.cff"
{ printf 'TEX1'; cat "$ROOT/paper/can_ca335_k25_ca336_k26_t4_v3_world_records.omp"; } | "$ROOT/build/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records_publish" > "$ROOT/paper/can_ca335_k25_ca336_k26_t4_v3_world_records.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/can_ca335_k25_ca336_k26_t4_v3_world_records.omp"; } | "$ROOT/build/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records_publish" > "$ROOT/paper/can_ca335_k25_ca336_k26_t4_v3_world_records.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/can_ca335_k25_ca336_k26_t4_v3_world_records.omp"; } | "$ROOT/build/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records_publish" > "$ROOT/paper/can_ca335_k25_ca336_k26_t4_v3_world_records.cff"
"$ROOT/build/omsci_qecc_252_210_7_d7_world_record_publish" > "$ROOT/paper/qecc_252_210_7_d7_world_record.tex"
"$ROOT/build/omsci_pte10_zsqrt6_class_number2_pair_publish" > "$ROOT/paper/pte10_zsqrt6_class_number2_pair.tex"
"$ROOT/build/omsci_pte10_zsqrt2_final_gap_world_record_publish" > "$ROOT/paper/pte10_zsqrt2_final_gap_world_record.tex"
"$ROOT/build/omsci_qecc_252_220_6_d6_world_record_publish" > "$ROOT/paper/qecc_252_220_6_d6_world_record.tex"
"$ROOT/build/omsci_qecc_248_216_6_d6_world_record_publish" > "$ROOT/paper/qecc_248_216_6_d6_world_record.tex"
"$ROOT/build/omsci_fmm_3x3x9_r63_cr207_world_record_publish" > "$ROOT/paper/fmm_3x3x9_r63_cr207_world_record.tex"
"$ROOT/build/omsci_fmm_4x5x5_r76_cr251_world_record_publish" > "$ROOT/paper/fmm_4x5x5_r76_cr251_world_record.tex"
"$ROOT/build/omsci_fmm_3x3x10_r69_cr258_world_record_publish" > "$ROOT/paper/fmm_3x3x10_r69_cr258_world_record.tex"
"$ROOT/build/omsci_fmm_2x2xp_shared_u_quad_world_records_publish" > "$ROOT/paper/fmm_2x2xp_shared_u_quad_world_records.tex"
"$ROOT/build/omsci_qecc_248_208_7_d7_world_record_publish" > "$ROOT/paper/qecc_248_208_7_d7_world_record.tex"
"$ROOT/build/omsci_qecc_252_204_8_d8_world_record_publish" > "$ROOT/paper/qecc_252_204_8_d8_world_record.tex"
"$ROOT/build/omsci_fmm_2x3xp_hyperoctahedral_triple_records_publish" > "$ROOT/paper/fmm_2x3xp_hyperoctahedral_triple_records.tex"
"$ROOT/build/omsci_pte10_real_quadratic_pell_trio_publish" > "$ROOT/paper/pte10_real_quadratic_pell_trio.tex"
"$ROOT/build/omsci_labs_17_world_records_n314_n588_publish" > "$ROOT/paper/labs_17_world_records_n314_n588.tex"
"$ROOT/build/omsci_qecc_231_183_8_d8_world_record_publish" > "$ROOT/paper/qecc_231_183_8_d8_world_record.tex"
{ printf 'TEX1'; cat "$ROOT/paper/integer_welch_superposition_collider.omp"; } | "$ROOT/build/omsci_integer_welch_superposition_collider_publish" > "$ROOT/paper/integer_welch_superposition_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/integer_welch_superposition_collider.omp"; } | "$ROOT/build/omsci_integer_welch_superposition_collider_publish" > "$ROOT/paper/integer_welch_superposition_collider.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/integer_welch_superposition_collider.omp"; } | "$ROOT/build/omsci_integer_welch_superposition_collider_publish" > "$ROOT/paper/integer_welch_superposition_collider.cff"
{ printf 'TEX1'; cat "$ROOT/paper/anti_subtour_chain_wall.omp"; } | "$ROOT/build/omsci_anti_subtour_chain_wall_publish" > "$ROOT/paper/anti_subtour_chain_wall.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/anti_subtour_chain_wall.omp"; } | "$ROOT/build/omsci_anti_subtour_chain_wall_publish" > "$ROOT/paper/anti_subtour_chain_wall.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/anti_subtour_chain_wall.omp"; } | "$ROOT/build/omsci_anti_subtour_chain_wall_publish" > "$ROOT/paper/anti_subtour_chain_wall.cff"
{ printf 'TEX1'; cat "$ROOT/paper/free_hcompat_2sat_v11.omp"; } | "$ROOT/build/omsci_free_hcompat_2sat_v11_publish" > "$ROOT/paper/free_hcompat_2sat_v11.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/free_hcompat_2sat_v11.omp"; } | "$ROOT/build/omsci_free_hcompat_2sat_v11_publish" > "$ROOT/paper/free_hcompat_2sat_v11.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/free_hcompat_2sat_v11.omp"; } | "$ROOT/build/omsci_free_hcompat_2sat_v11_publish" > "$ROOT/paper/free_hcompat_2sat_v11.cff"
{ printf 'TEX1'; cat "$ROOT/paper/ood_directed_tour_v12.omp"; } | "$ROOT/build/omsci_ood_directed_tour_v12_publish" > "$ROOT/paper/ood_directed_tour_v12.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/ood_directed_tour_v12.omp"; } | "$ROOT/build/omsci_ood_directed_tour_v12_publish" > "$ROOT/paper/ood_directed_tour_v12.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/ood_directed_tour_v12.omp"; } | "$ROOT/build/omsci_ood_directed_tour_v12_publish" > "$ROOT/paper/ood_directed_tour_v12.cff"
{ printf 'TEX1'; cat "$ROOT/paper/active_pipeline_invention_v13.omp"; } | "$ROOT/build/omsci_active_pipeline_invention_v13_publish" > "$ROOT/paper/active_pipeline_invention_v13.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/active_pipeline_invention_v13.omp"; } | "$ROOT/build/omsci_active_pipeline_invention_v13_publish" > "$ROOT/paper/active_pipeline_invention_v13.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/active_pipeline_invention_v13.omp"; } | "$ROOT/build/omsci_active_pipeline_invention_v13_publish" > "$ROOT/paper/active_pipeline_invention_v13.cff"
{ printf 'TEX1'; cat "$ROOT/paper/phase_transition_exact_bnb_v14.omp"; } | "$ROOT/build/omsci_phase_transition_exact_bnb_v14_publish" > "$ROOT/paper/phase_transition_exact_bnb_v14.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/phase_transition_exact_bnb_v14.omp"; } | "$ROOT/build/omsci_phase_transition_exact_bnb_v14_publish" > "$ROOT/paper/phase_transition_exact_bnb_v14.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/phase_transition_exact_bnb_v14.omp"; } | "$ROOT/build/omsci_phase_transition_exact_bnb_v14_publish" > "$ROOT/paper/phase_transition_exact_bnb_v14.cff"
{ printf 'TEX1'; cat "$ROOT/paper/blossom_snark_exact_bnb_v15.omp"; } | "$ROOT/build/omsci_blossom_snark_exact_bnb_v15_publish" > "$ROOT/paper/blossom_snark_exact_bnb_v15.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/blossom_snark_exact_bnb_v15.omp"; } | "$ROOT/build/omsci_blossom_snark_exact_bnb_v15_publish" > "$ROOT/paper/blossom_snark_exact_bnb_v15.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/blossom_snark_exact_bnb_v15.omp"; } | "$ROOT/build/omsci_blossom_snark_exact_bnb_v15_publish" > "$ROOT/paper/blossom_snark_exact_bnb_v15.cff"
{ printf 'TEX1'; cat "$ROOT/paper/single_portal_triangle_contraction_ce15.omp"; } | "$ROOT/build/omsci_single_portal_triangle_contraction_ce15_publish" > "$ROOT/paper/single_portal_triangle_contraction_ce15.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/single_portal_triangle_contraction_ce15.omp"; } | "$ROOT/build/omsci_single_portal_triangle_contraction_ce15_publish" > "$ROOT/paper/single_portal_triangle_contraction_ce15.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/single_portal_triangle_contraction_ce15.omp"; } | "$ROOT/build/omsci_single_portal_triangle_contraction_ce15_publish" > "$ROOT/paper/single_portal_triangle_contraction_ce15.cff"
{ printf 'TEX1'; cat "$ROOT/paper/brouwer_cwc_d12_wave2_world_records.omp"; } | "$ROOT/build/omsci_brouwer_cwc_d12_wave2_world_records_publish" > "$ROOT/paper/brouwer_cwc_d12_wave2_world_records.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/brouwer_cwc_d12_wave2_world_records.omp"; } | "$ROOT/build/omsci_brouwer_cwc_d12_wave2_world_records_publish" > "$ROOT/paper/brouwer_cwc_d12_wave2_world_records.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/brouwer_cwc_d12_wave2_world_records.omp"; } | "$ROOT/build/omsci_brouwer_cwc_d12_wave2_world_records_publish" > "$ROOT/paper/brouwer_cwc_d12_wave2_world_records.cff"
{ printf 'TEX1'; cat "$ROOT/paper/three_edge_cut_contraction_v16.omp"; } | "$ROOT/build/omsci_three_edge_cut_contraction_v16_publish" > "$ROOT/paper/three_edge_cut_contraction_v16.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/three_edge_cut_contraction_v16.omp"; } | "$ROOT/build/omsci_three_edge_cut_contraction_v16_publish" > "$ROOT/paper/three_edge_cut_contraction_v16.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/three_edge_cut_contraction_v16.omp"; } | "$ROOT/build/omsci_three_edge_cut_contraction_v16_publish" > "$ROOT/paper/three_edge_cut_contraction_v16.cff"
{ printf 'TEX1'; cat "$ROOT/paper/four_cut_transfer_cdcl_giants_v17.omp"; } | "$ROOT/build/omsci_four_cut_transfer_cdcl_giants_v17_publish" > "$ROOT/paper/four_cut_transfer_cdcl_giants_v17.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/four_cut_transfer_cdcl_giants_v17.omp"; } | "$ROOT/build/omsci_four_cut_transfer_cdcl_giants_v17_publish" > "$ROOT/paper/four_cut_transfer_cdcl_giants_v17.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/four_cut_transfer_cdcl_giants_v17.omp"; } | "$ROOT/build/omsci_four_cut_transfer_cdcl_giants_v17_publish" > "$ROOT/paper/four_cut_transfer_cdcl_giants_v17.cff"
{ printf 'TEX1'; cat "$ROOT/paper/asymmetric_tsp_chain_bounds_v18.omp"; } | "$ROOT/build/omsci_asymmetric_tsp_chain_bounds_v18_publish" > "$ROOT/paper/asymmetric_tsp_chain_bounds_v18.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/asymmetric_tsp_chain_bounds_v18.omp"; } | "$ROOT/build/omsci_asymmetric_tsp_chain_bounds_v18_publish" > "$ROOT/paper/asymmetric_tsp_chain_bounds_v18.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/asymmetric_tsp_chain_bounds_v18.omp"; } | "$ROOT/build/omsci_asymmetric_tsp_chain_bounds_v18_publish" > "$ROOT/paper/asymmetric_tsp_chain_bounds_v18.cff"
{ printf 'TEX1'; cat "$ROOT/paper/gap_gated_closed_atsp_v19.omp"; } | "$ROOT/build/omsci_gap_gated_closed_atsp_v19_publish" > "$ROOT/paper/gap_gated_closed_atsp_v19.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/gap_gated_closed_atsp_v19.omp"; } | "$ROOT/build/omsci_gap_gated_closed_atsp_v19_publish" > "$ROOT/paper/gap_gated_closed_atsp_v19.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/gap_gated_closed_atsp_v19.omp"; } | "$ROOT/build/omsci_gap_gated_closed_atsp_v19_publish" > "$ROOT/paper/gap_gated_closed_atsp_v19.cff"
{ printf 'TEX1'; cat "$ROOT/paper/ten_family_active_meta_invention_v20.omp"; } | "$ROOT/build/omsci_ten_family_active_meta_invention_v20_publish" > "$ROOT/paper/ten_family_active_meta_invention_v20.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/ten_family_active_meta_invention_v20.omp"; } | "$ROOT/build/omsci_ten_family_active_meta_invention_v20_publish" > "$ROOT/paper/ten_family_active_meta_invention_v20.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/ten_family_active_meta_invention_v20.omp"; } | "$ROOT/build/omsci_ten_family_active_meta_invention_v20_publish" > "$ROOT/paper/ten_family_active_meta_invention_v20.cff"
{ printf 'TEX1'; cat "$ROOT/paper/directed_hypohamiltonian_discovery_v21.omp"; } | "$ROOT/build/omsci_directed_hypohamiltonian_discovery_v21_publish" > "$ROOT/paper/directed_hypohamiltonian_discovery_v21.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/directed_hypohamiltonian_discovery_v21.omp"; } | "$ROOT/build/omsci_directed_hypohamiltonian_discovery_v21_publish" > "$ROOT/paper/directed_hypohamiltonian_discovery_v21.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/directed_hypohamiltonian_discovery_v21.omp"; } | "$ROOT/build/omsci_directed_hypohamiltonian_discovery_v21_publish" > "$ROOT/paper/directed_hypohamiltonian_discovery_v21.cff"

# Negative control on omsci_publish: 1-byte tampered S2 witness (offset 192) must fail with rc=61 and 0 stdout
cp "$ROOT/paper/inaugural.omp" "$ROOT/build/tampered.omp"
printf '\000' | dd of="$ROOT/build/tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/tampered.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/build/tampered.tex"
TRC="$?"
set -e
rm -f "$ROOT/build/tampered.omp"
if [ "$TRC" -ne 61 ] || [ -s "$ROOT/build/tampered.tex" ]; then
  echo "FAIL: tampered capsule was not refused cleanly (rc=$TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered.tex"
echo "  publish_neg_ctrl_tampered_capsule PASS rc=61 bytes_emitted=0"

# Negative control on omsci_millennium_collider_publish: 1-byte tampered S2 witness (offset 192) must fail with rc=61 and 0 stdout
cp "$ROOT/paper/millennium_math_collider.omp" "$ROOT/build/tampered_p34.omp"
printf '\000' | dd of="$ROOT/build/tampered_p34.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/tampered_p34.omp"; } | "$ROOT/build/omsci_millennium_collider_publish" > "$ROOT/build/tampered_p34.tex"
TRC34="$?"
set -e
rm -f "$ROOT/build/tampered_p34.omp"
if [ "$TRC34" -ne 61 ] || [ -s "$ROOT/build/tampered_p34.tex" ]; then
  echo "FAIL: tampered Paper #34 capsule was not refused cleanly (rc=$TRC34)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_p34.tex"
echo "  publish_p34_neg_ctrl_tampered_capsule PASS rc=61 bytes_emitted=0"

# Negative control on omsci_bsd_collider_publish: 1-byte tampered S2 witness (offset 192) must fail with rc=61 and 0 stdout
cp "$ROOT/paper/bsd_collider.omp" "$ROOT/build/tampered_p35.omp"
printf '\000' | dd of="$ROOT/build/tampered_p35.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/tampered_p35.omp"; } | "$ROOT/build/omsci_bsd_collider_publish" > "$ROOT/build/tampered_p35.tex"
TRC35="$?"
set -e
rm -f "$ROOT/build/tampered_p35.omp"
if [ "$TRC35" -ne 61 ] || [ -s "$ROOT/build/tampered_p35.tex" ]; then
  echo "FAIL: tampered Paper #35 capsule was not refused cleanly (rc=$TRC35)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_p35.tex"
echo "  publish_p35_neg_ctrl_tampered_capsule PASS rc=61 bytes_emitted=0"

# Keep the positive control and rejection cases on the live capsule list.
sh "$ROOT/sync_library.sh"
sh "$ROOT/sync_library.sh" --test-capsules

cp "$ROOT/paper/partition_ramanujan_congruence_collider.omp" "$ROOT/build/partition_ram_tampered.omp"
printf '\377' | dd of="$ROOT/build/partition_ram_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/partition_ram_tampered.omp"; } | "$ROOT/build/omsci_partition_ramanujan_publish" > "$ROOT/build/tampered_partition_ram.tex"
P55TRC="$?"
set -e
rm -f "$ROOT/build/partition_ram_tampered.omp"
if [ "$P55TRC" -ne 61 ] || [ -s "$ROOT/build/tampered_partition_ram.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by partition_ramanujan publisher (rc=$P55TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_partition_ram.tex"
echo "  partition_ramanujan_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/waring_sums_of_powers_collider.omp"; } | "$ROOT/build/omsci_partition_ramanujan_publish" > "$ROOT/build/swapped_partition_ram.tex"
P55SRC="$?"
set -e
if [ "$P55SRC" -ne 61 ] || [ -s "$ROOT/build/swapped_partition_ram.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by partition_ramanujan publisher (rc=$P55SRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_partition_ram.tex"
echo "  partition_ramanujan_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/waring_sums_of_powers_collider.omp" "$ROOT/build/waring_sums_tampered.omp"
printf '\377' | dd of="$ROOT/build/waring_sums_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/waring_sums_tampered.omp"; } | "$ROOT/build/omsci_waring_sums_publish" > "$ROOT/build/tampered_waring_sums.tex"
W54TRC="$?"
set -e
rm -f "$ROOT/build/waring_sums_tampered.omp"
if [ "$W54TRC" -ne 61 ] || [ -s "$ROOT/build/tampered_waring_sums.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by waring_sums publisher (rc=$W54TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_waring_sums.tex"
echo "  waring_sums_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/mertens_chebyshev_prime_collider.omp"; } | "$ROOT/build/omsci_waring_sums_publish" > "$ROOT/build/swapped_waring_sums.tex"
W54SRC="$?"
set -e
if [ "$W54SRC" -ne 61 ] || [ -s "$ROOT/build/swapped_waring_sums.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by waring_sums publisher (rc=$W54SRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_waring_sums.tex"
echo "  waring_sums_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/mertens_chebyshev_prime_collider.omp" "$ROOT/build/mertens_chebyshev_tampered.omp"
printf '\377' | dd of="$ROOT/build/mertens_chebyshev_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/mertens_chebyshev_tampered.omp"; } | "$ROOT/build/omsci_mertens_chebyshev_publish" > "$ROOT/build/tampered_mertens_chebyshev.tex"
MTRC="$?"
set -e
rm -f "$ROOT/build/mertens_chebyshev_tampered.omp"
if [ "$MTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_mertens_chebyshev.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by mertens_chebyshev publisher (rc=$MTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_mertens_chebyshev.tex"
echo "  mertens_chebyshev_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/pell_cf_class_number_collider.omp"; } | "$ROOT/build/omsci_mertens_chebyshev_publish" > "$ROOT/build/swapped_mertens_chebyshev.tex"
MSRC="$?"
set -e
if [ "$MSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_mertens_chebyshev.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by mertens_chebyshev publisher (rc=$MSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_mertens_chebyshev.tex"
echo "  mertens_chebyshev_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/pell_cf_class_number_collider.omp" "$ROOT/build/pell_cf_tampered.omp"
printf '\377' | dd of="$ROOT/build/pell_cf_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/pell_cf_tampered.omp"; } | "$ROOT/build/omsci_pell_cf_publish" > "$ROOT/build/tampered_pell_cf.tex"
P52TRC="$?"
set -e
rm -f "$ROOT/build/pell_cf_tampered.omp"
if [ "$P52TRC" -ne 61 ] || [ -s "$ROOT/build/tampered_pell_cf.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by pell_cf publisher (rc=$P52TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_pell_cf.tex"
echo "  pell_cf_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/van_der_waerden_schur_collider.omp"; } | "$ROOT/build/omsci_pell_cf_publish" > "$ROOT/build/swapped_pell_cf.tex"
P52SRC="$?"
set -e
if [ "$P52SRC" -ne 61 ] || [ -s "$ROOT/build/swapped_pell_cf.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by pell_cf publisher (rc=$P52SRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_pell_cf.tex"
echo "  pell_cf_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/collatz_2adic_parity_cycle_collider.omp" "$ROOT/build/collatz_2adic_tampered.omp"
printf '\377' | dd of="$ROOT/build/collatz_2adic_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/collatz_2adic_tampered.omp"; } | "$ROOT/build/omsci_collatz_2adic_publish" > "$ROOT/build/tampered_collatz_2adic.tex"
CTRC="$?"
set -e
rm -f "$ROOT/build/collatz_2adic_tampered.omp"
if [ "$CTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_collatz_2adic.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by collatz_2adic publisher (rc=$CTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_collatz_2adic.tex"
echo "  collatz_2adic_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/van_der_waerden_schur_collider.omp"; } | "$ROOT/build/omsci_collatz_2adic_publish" > "$ROOT/build/swapped_collatz_2adic.tex"
CSRC="$?"
set -e
if [ "$CSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_collatz_2adic.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by collatz_2adic publisher (rc=$CSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_collatz_2adic.tex"
echo "  collatz_2adic_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/abc_frey_szpiro_bsd_collider.omp" "$ROOT/build/abc_frey_tampered.omp"
printf '\377' | dd of="$ROOT/build/abc_frey_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/abc_frey_tampered.omp"; } | "$ROOT/build/omsci_abc_frey_szpiro_bsd_collider_publish" > "$ROOT/build/tampered_abc_frey.tex"
ABCTRC="$?"
set -e
rm -f "$ROOT/build/abc_frey_tampered.omp"
if [ "$ABCTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_abc_frey.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by abc_frey publisher (rc=$ABCTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_abc_frey.tex"
echo "  abc_frey_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/bsd_cubic_twist_3selmer.omp"; } | "$ROOT/build/omsci_abc_frey_szpiro_bsd_collider_publish" > "$ROOT/build/swapped_abc_frey.tex"
ABCSRC="$?"
set -e
if [ "$ABCSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_abc_frey.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by abc_frey publisher (rc=$ABCSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_abc_frey.tex"
echo "  abc_frey_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/van_der_waerden_schur_collider.omp" "$ROOT/build/vdw_schur_tampered.omp"
printf '\377' | dd of="$ROOT/build/vdw_schur_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/vdw_schur_tampered.omp"; } | "$ROOT/build/omsci_vdw_schur_publish" > "$ROOT/build/tampered_vdw_schur.tex"
VSTRC="$?"
set -e
rm -f "$ROOT/build/vdw_schur_tampered.omp"
if [ "$VSTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_vdw_schur.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by vdw_schur publisher (rc=$VSTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_vdw_schur.tex"
echo "  vdw_schur_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/hadamard_williamson_collider.omp"; } | "$ROOT/build/omsci_vdw_schur_publish" > "$ROOT/build/swapped_vdw_schur.tex"
VSSRC="$?"
set -e
if [ "$VSSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_vdw_schur.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by vdw_schur publisher (rc=$VSSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_vdw_schur.tex"
echo "  vdw_schur_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/hadamard_williamson_collider.omp" "$ROOT/build/hadamard_williamson_tampered.omp"
printf '\377' | dd of="$ROOT/build/hadamard_williamson_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/hadamard_williamson_tampered.omp"; } | "$ROOT/build/omsci_hadamard_williamson_publish" > "$ROOT/build/tampered_hadamard_williamson.tex"
HWTRC="$?"
set -e
rm -f "$ROOT/build/hadamard_williamson_tampered.omp"
if [ "$HWTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_hadamard_williamson.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by hadamard_williamson publisher (rc=$HWTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_hadamard_williamson.tex"
echo "  hadamard_williamson_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/golomb_sidon_ruler_collider.omp"; } | "$ROOT/build/omsci_hadamard_williamson_publish" > "$ROOT/build/swapped_hadamard_williamson.tex"
HWSRC="$?"
set -e
if [ "$HWSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_hadamard_williamson.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by hadamard_williamson publisher (rc=$HWSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_hadamard_williamson.tex"
echo "  hadamard_williamson_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/golomb_sidon_ruler_collider.omp" "$ROOT/build/golomb_sidon_tampered.omp"
printf '\377' | dd of="$ROOT/build/golomb_sidon_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/golomb_sidon_tampered.omp"; } | "$ROOT/build/omsci_golomb_sidon_publish" > "$ROOT/build/tampered_golomb_sidon.tex"
GSTRC="$?"
set -e
rm -f "$ROOT/build/golomb_sidon_tampered.omp"
if [ "$GSTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_golomb_sidon.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by golomb_sidon publisher (rc=$GSTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_golomb_sidon.tex"
echo "  golomb_sidon_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/ramsey_circulant_paley_collider.omp"; } | "$ROOT/build/omsci_golomb_sidon_publish" > "$ROOT/build/swapped_golomb_sidon.tex"
GSSRC="$?"
set -e
if [ "$GSSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_golomb_sidon.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by golomb_sidon publisher (rc=$GSSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_golomb_sidon.tex"
echo "  golomb_sidon_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/ramsey_circulant_paley_collider.omp" "$ROOT/build/ramsey_circ_tampered.omp"
printf '\377' | dd of="$ROOT/build/ramsey_circ_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/ramsey_circ_tampered.omp"; } | "$ROOT/build/omsci_ramsey_circulant_publish" > "$ROOT/build/tampered_ramsey_circ.tex"
RCTRC="$?"
set -e
rm -f "$ROOT/build/ramsey_circ_tampered.omp"
if [ "$RCTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_ramsey_circ.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by ramsey_circulant publisher (rc=$RCTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_ramsey_circ.tex"
echo "  ramsey_circ_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/asymmetric_bipartite_witt_collider.omp"; } | "$ROOT/build/omsci_ramsey_circulant_publish" > "$ROOT/build/swapped_ramsey_circ.tex"
RCSRC="$?"
set -e
if [ "$RCSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_ramsey_circ.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by ramsey_circulant publisher (rc=$RCSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_ramsey_circ.tex"
echo "  ramsey_circ_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/asymmetric_bipartite_witt_collider.omp" "$ROOT/build/asym_bipartite_tampered.omp"
printf '\377' | dd of="$ROOT/build/asym_bipartite_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/asym_bipartite_tampered.omp"; } | "$ROOT/build/omsci_asymmetric_bipartite_publish" > "$ROOT/build/tampered_asym_bipartite.tex"
ABTRC="$?"
set -e
rm -f "$ROOT/build/asym_bipartite_tampered.omp"
if [ "$ABTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_asym_bipartite.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by asymmetric_bipartite publisher (rc=$ABTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_asym_bipartite.tex"
echo "  asym_bipartite_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/ultrametric_bipartite_collider.omp"; } | "$ROOT/build/omsci_asymmetric_bipartite_publish" > "$ROOT/build/swapped_asym_bipartite.tex"
ABSRC="$?"
set -e
if [ "$ABSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_asym_bipartite.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by asymmetric_bipartite publisher (rc=$ABSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_asym_bipartite.tex"
echo "  asym_bipartite_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/navier_stokes_biot_savart_collider.omp" "$ROOT/build/nsbs_tampered.omp"
printf '\377' | dd of="$ROOT/build/nsbs_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/nsbs_tampered.omp"; } | "$ROOT/build/omsci_navier_stokes_biot_savart_publish" > "$ROOT/build/tampered_nsbs.tex"
NSTRC="$?"
set -e
rm -f "$ROOT/build/nsbs_tampered.omp"
if [ "$NSTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_nsbs.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by navier_stokes_biot_savart publisher (rc=$NSTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_nsbs.tex"
echo "  nsbs_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_navier_stokes_biot_savart_publish" > "$ROOT/build/swapped_nsbs.tex"
NSSRC="$?"
set -e
if [ "$NSSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_nsbs.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by navier_stokes_biot_savart publisher (rc=$NSSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_nsbs.tex"
echo "  nsbs_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/bsd_cassels_tate_4selmer.omp"; } | "$ROOT/build/omsci_bsd_noncm_murmuration_harmonics_publish" > "$ROOT/build/swapped_noncm.tex"
SW42RC="$?"
set -e
if [ "$SW42RC" -ne 61 ] || [ -s "$ROOT/build/swapped_noncm.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by noncm_murmuration publisher (rc=$SW42RC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_noncm.tex"
echo "  noncm_murm_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/su2_wilson_rg_tomography_collider.omp" "$ROOT/build/su2rg_tampered.omp"
printf '\377' | dd of="$ROOT/build/su2rg_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/su2rg_tampered.omp"; } | "$ROOT/build/omsci_su2_wilson_rg_publish" > "$ROOT/build/tampered_su2rg.tex"
S2TRC="$?"
set -e
rm -f "$ROOT/build/su2rg_tampered.omp"
if [ "$S2TRC" -ne 61 ] || [ -s "$ROOT/build/tampered_su2rg.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by su2_wilson_rg publisher (rc=$S2TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_su2rg.tex"
echo "  su2_wilson_rg_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_su2_wilson_rg_publish" > "$ROOT/build/swapped_su2rg.tex"
S2SRC="$?"
set -e
if [ "$S2SRC" -ne 61 ] || [ -s "$ROOT/build/swapped_su2rg.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by su2_wilson_rg publisher (rc=$S2SRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_su2rg.tex"
echo "  su2_wilson_rg_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/matmul4x4_hensel_collider.omp" "$ROOT/build/matmul4x4_tampered.omp"
printf '\377' | dd of="$ROOT/build/matmul4x4_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/matmul4x4_tampered.omp"; } | "$ROOT/build/omsci_matmul4x4_hensel_publish" > "$ROOT/build/tampered_matmul4x4.tex"
M4TRC="$?"
set -e
rm -f "$ROOT/build/matmul4x4_tampered.omp"
if [ "$M4TRC" -ne 61 ] || [ -s "$ROOT/build/tampered_matmul4x4.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by matmul4x4 publisher (rc=$M4TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_matmul4x4.tex"
echo "  matmul4x4_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_matmul4x4_hensel_publish" > "$ROOT/build/swapped_matmul4x4.tex"
M4SRC="$?"
set -e
if [ "$M4SRC" -ne 61 ] || [ -s "$ROOT/build/swapped_matmul4x4.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by matmul4x4 publisher (rc=$M4SRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_matmul4x4.tex"
echo "  matmul4x4_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/mcsp_witt_ghost_collider.omp" "$ROOT/build/mcsp_tampered.omp"
printf '\377' | dd of="$ROOT/build/mcsp_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/mcsp_tampered.omp"; } | "$ROOT/build/omsci_mcsp_witt_ghost_publish" > "$ROOT/build/tampered_mcsp.tex"
MTRC="$?"
set -e
rm -f "$ROOT/build/mcsp_tampered.omp"
if [ "$MTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_mcsp.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by mcsp publisher (rc=$MTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_mcsp.tex"
echo "  mcsp_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_mcsp_witt_ghost_publish" > "$ROOT/build/swapped_mcsp.tex"
MSRC="$?"
set -e
if [ "$MSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_mcsp.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by mcsp publisher (rc=$MSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_mcsp.tex"
echo "  mcsp_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_bsd_cassels_tate_4selmer_publish" > "$ROOT/build/swapped_ct4s.tex"
SW38RC="$?"
set -e
if [ "$SW38RC" -ne 61 ] || [ -s "$ROOT/build/swapped_ct4s.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by ct4s publisher (rc=$SW38RC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_ct4s.tex"
echo "  ct4s_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/bsd_cubic_twist_3selmer.omp" "$ROOT/build/cubic3s_tampered.omp"
printf '\377' | dd of="$ROOT/build/cubic3s_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/cubic3s_tampered.omp"; } | "$ROOT/build/omsci_bsd_cubic_twist_3selmer_publish" > "$ROOT/build/tampered_cubic3s.tex"
C3TRC="$?"
set -e
rm -f "$ROOT/build/cubic3s_tampered.omp"
if [ "$C3TRC" -ne 61 ] || [ -s "$ROOT/build/tampered_cubic3s.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by cubic3s publisher (rc=$C3TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_cubic3s.tex"
echo "  cubic3s_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_bsd_cubic_twist_3selmer_publish" > "$ROOT/build/swapped_cubic3s.tex"
SW46RC="$?"
set -e
if [ "$SW46RC" -ne 61 ] || [ -s "$ROOT/build/swapped_cubic3s.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by cubic3s publisher (rc=$SW46RC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_cubic3s.tex"
echo "  cubic3s_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_ultrametric_bipartite_publish" > "$ROOT/build/swapped_bipartite.tex"
SWRC="$?"
set -e
if [ "$SWRC" -ne 61 ] || [ -s "$ROOT/build/swapped_bipartite.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by bipartite publisher (rc=$SWRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_bipartite.tex"
echo "  bipartite_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/open_kissing_collider.omp" "$ROOT/build/kissing_tampered.omp"
printf '\377' | dd of="$ROOT/build/kissing_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/kissing_tampered.omp"; } | "$ROOT/build/omsci_open_kissing_publish" > "$ROOT/build/tampered_kissing.tex"
KTRC="$?"
set -e
rm -f "$ROOT/build/kissing_tampered.omp"
if [ "$KTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_kissing.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by open_kissing publisher (rc=$KTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_kissing.tex"
echo "  open_kissing_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/ultrametric_bipartite_collider.omp"; } | "$ROOT/build/omsci_open_kissing_publish" > "$ROOT/build/swapped_kissing.tex"
KSRC="$?"
set -e
if [ "$KSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_kissing.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by open_kissing publisher (rc=$KSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_kissing.tex"
echo "  open_kissing_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/bsd_rank4_higher_derivatives.omp" "$ROOT/build/bsd_rank4_tampered.omp"
printf '\377' | dd of="$ROOT/build/bsd_rank4_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/bsd_rank4_tampered.omp"; } | "$ROOT/build/omsci_bsd_rank4_higher_derivatives_publish" > "$ROOT/build/tampered_bsd_rank4.tex"
R4TRC="$?"
set -e
rm -f "$ROOT/build/bsd_rank4_tampered.omp"
if [ "$R4TRC" -ne 61 ] || [ -s "$ROOT/build/tampered_bsd_rank4.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by bsd_rank4 publisher (rc=$R4TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_bsd_rank4.tex"
echo "  bsd_rank4_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/bsd_collider.omp"; } | "$ROOT/build/omsci_bsd_rank4_higher_derivatives_publish" > "$ROOT/build/swapped_bsd_rank4.tex"
R4SRC="$?"
set -e
if [ "$R4SRC" -ne 61 ] || [ -s "$ROOT/build/swapped_bsd_rank4.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by bsd_rank4 publisher (rc=$R4SRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_bsd_rank4.tex"
echo "  bsd_rank4_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/discrete_quantum_tur_collider.omp" "$ROOT/build/dqt_tampered.omp"
printf '\377' | dd of="$ROOT/build/dqt_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/dqt_tampered.omp"; } | "$ROOT/build/omsci_discrete_quantum_tur_collider_publish" > "$ROOT/build/tampered_dqt.tex"
DQTTRC="$?"
set -e
rm -f "$ROOT/build/dqt_tampered.omp"
if [ "$DQTTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_dqt.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by discrete_quantum_tur publisher (rc=$DQTTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_dqt.tex"
echo "  discrete_quantum_tur_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/integer_welch_superposition_collider.omp"; } | "$ROOT/build/omsci_discrete_quantum_tur_collider_publish" > "$ROOT/build/swapped_dqt.tex"
DQTSRC="$?"
set -e
if [ "$DQTSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_dqt.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by discrete_quantum_tur publisher (rc=$DQTSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_dqt.tex"
echo "  discrete_quantum_tur_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/integer_welch_superposition_collider.omp" "$ROOT/build/welch_tampered.omp"
printf '\377' | dd of="$ROOT/build/welch_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/welch_tampered.omp"; } | "$ROOT/build/omsci_integer_welch_superposition_collider_publish" > "$ROOT/build/tampered_welch.tex"
WELCHTRC="$?"
set -e
rm -f "$ROOT/build/welch_tampered.omp"
if [ "$WELCHTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_welch.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by integer_welch_superposition publisher (rc=$WELCHTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_welch.tex"
echo "  integer_welch_superposition_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/discrete_quantum_tur_collider.omp"; } | "$ROOT/build/omsci_integer_welch_superposition_collider_publish" > "$ROOT/build/swapped_welch.tex"
WELCHSRC="$?"
set -e
if [ "$WELCHSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_welch.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by integer_welch_superposition publisher (rc=$WELCHSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_welch.tex"
echo "  integer_welch_superposition_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/omega_million_uring_collider.omp" "$ROOT/build/om_uring_tampered.omp"
printf '\252' | dd of="$ROOT/build/om_uring_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/om_uring_tampered.omp"; } | "$ROOT/build/omsci_omega_million_uring_publish" > "$ROOT/build/tampered_om_uring.tex"
OMUTRC="$?"
set -e
rm -f "$ROOT/build/om_uring_tampered.omp"
if [ "$OMUTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_om_uring.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by omega_million_uring publisher (rc=$OMUTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_om_uring.tex"
echo "  omega_million_uring_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/discrete_quantum_tur_collider.omp"; } | "$ROOT/build/omsci_omega_million_uring_publish" > "$ROOT/build/swapped_om_uring.tex"
OMUSRC="$?"
set -e
if [ "$OMUSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_om_uring.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by omega_million_uring publisher (rc=$OMUSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_om_uring.tex"
echo "  omega_million_uring_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/matmul_universal_lb.omp" "$ROOT/build/matmul_lb_tampered.omp"
printf '\252' | dd of="$ROOT/build/matmul_lb_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/matmul_lb_tampered.omp"; } | "$ROOT/build/omsci_matmul_universal_lb_publish" > "$ROOT/build/tampered_matmul_lb.tex"
MMTRC="$?"
set -e
rm -f "$ROOT/build/matmul_lb_tampered.omp"
if [ "$MMTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_matmul_lb.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by matmul_universal_lb publisher (rc=$MMTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_matmul_lb.tex"
echo "  matmul_universal_lb_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/omega_million_uring_collider.omp"; } | "$ROOT/build/omsci_matmul_universal_lb_publish" > "$ROOT/build/swapped_matmul_lb.tex"
MMSRC="$?"
set -e
if [ "$MMSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_matmul_lb.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by matmul_universal_lb publisher (rc=$MMSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_matmul_lb.tex"
echo "  matmul_universal_lb_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/hec_n6_seven_new_facet_orbits.omp" "$ROOT/build/hec_n6_tampered.omp"
printf '\252' | dd of="$ROOT/build/hec_n6_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/hec_n6_tampered.omp"; } | "$ROOT/build/omsci_hec_n6_seven_new_facet_orbits_publish" > "$ROOT/build/tampered_hec_n6.tex"
HNTRC="$?"
set -e
rm -f "$ROOT/build/hec_n6_tampered.omp"
if [ "$HNTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_hec_n6.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by hec_n6_seven_new_facet_orbits publisher (rc=$HNTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_hec_n6.tex"
echo "  hec_n6_seven_new_facet_orbits_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/matmul_universal_lb.omp"; } | "$ROOT/build/omsci_hec_n6_seven_new_facet_orbits_publish" > "$ROOT/build/swapped_hec_n6.tex"
HNSRC="$?"
set -e
if [ "$HNSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_hec_n6.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by hec_n6_seven_new_facet_orbits publisher (rc=$HNSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_hec_n6.tex"
echo "  hec_n6_seven_new_facet_orbits_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/qec_stabilizer_world_records.omp" "$ROOT/build/qec_tampered.omp"
printf '\252' | dd of="$ROOT/build/qec_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/qec_tampered.omp"; } | "$ROOT/build/omsci_qec_stabilizer_world_records_publish" > "$ROOT/build/tampered_qec.tex"
QECTRC="$?"
set -e
rm -f "$ROOT/build/qec_tampered.omp"
if [ "$QECTRC" -ne 61 ] || [ -s "$ROOT/build/tampered_qec.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by qec_stabilizer_world_records publisher (rc=$QECTRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_qec.tex"
echo "  qec_stabilizer_world_records_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/hec_n6_seven_new_facet_orbits.omp"; } | "$ROOT/build/omsci_qec_stabilizer_world_records_publish" > "$ROOT/build/swapped_qec.tex"
QECSRC="$?"
set -e
if [ "$QECSRC" -ne 61 ] || [ -s "$ROOT/build/swapped_qec.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by qec_stabilizer_world_records publisher (rc=$QECSRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_qec.tex"
echo "  qec_stabilizer_world_records_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

cp "$ROOT/paper/substrate_intelligence_empirical_collider.omp" "$ROOT/build/sub_int_tampered.omp"
printf '\252' | dd of="$ROOT/build/sub_int_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/sub_int_tampered.omp"; } | "$ROOT/build/omsci_substrate_intelligence_empirical_publish" > "$ROOT/build/tampered_sub_int.tex"
SITRC="$?"
set -e
rm -f "$ROOT/build/sub_int_tampered.omp"
if [ "$SITRC" -ne 61 ] || [ -s "$ROOT/build/tampered_sub_int.tex" ]; then
  echo "FAIL: 1-byte tampered capsule was not refused cleanly by substrate_intelligence_empirical publisher (rc=$SITRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered_sub_int.tex"
echo "  substrate_intelligence_empirical_neg_ctrl_1byte_tamper PASS rc=61 bytes_emitted=0"

set +e
{ printf 'TEX1'; cat "$ROOT/paper/hec_n7_nine_new_facet_orbits.omp"; } | "$ROOT/build/omsci_substrate_intelligence_empirical_publish" > "$ROOT/build/swapped_sub_int.tex"
SISRC="$?"
set -e
if [ "$SISRC" -ne 61 ] || [ -s "$ROOT/build/swapped_sub_int.tex" ]; then
  echo "FAIL: swapped capsule was not refused cleanly by substrate_intelligence_empirical publisher (rc=$SISRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/swapped_sub_int.tex"
echo "  substrate_intelligence_empirical_neg_ctrl_swapped_capsule PASS rc=61 bytes_emitted=0"

echo "[5/6] Testing Zenodo & alphaXiv gatekeepers (dry-run + unconfirmed LIVE0/PUBX0 refusal rc=67)..."
# The archived inaugural has no native pair. Check proof and prose refusals separately.
legacy_rc=0
"$ROOT/publish_zenodo.sh" --sandbox --dry-run > "$ROOT/build/inaugural-proof.log" 2>&1 || legacy_rc=$?
[ "$legacy_rc" -eq 64 ] && grep -Fq 'axiom-free Evidentia replay' "$ROOT/build/inaugural-proof.log" || exit 1
legacy_rc=0
{ printf 0; cat "$ROOT/paper/paper.tex"; printf '\n'; cat "$ROOT/paper/.zenodo.json"; } |
  "$ROOT/build/omsci_paper_lint" > "$ROOT/build/inaugural-lint.log" 2>&1 || legacy_rc=$?
if [ "$legacy_rc" -ne 77 ] || ! grep -Fq 'PAPER_LINT: FAIL rc=77 stack_litany=' "$ROOT/build/inaugural-lint.log" ||
    grep -Fq 'AUTHORIZED=1' "$ROOT/build/inaugural-lint.log"; then
  echo "FAIL: expected the archived inaugural prose to fail the current lint (rc=$legacy_rc)" >&2
  exit 1
fi
echo "  inaugural_prose_neg_ctrl PASS rc=77"
# Exercise a valid preprint through the sandbox route. This tests the
# publisher locally. Live uploads also include both archives and all logs.
sh "$ROOT/publish_bundle.sh" --sandbox --dry-run --zenodo-only \
  proof_carrying_physics_tile_compiler ProofCarryingPhysicsTileCompiler.evp > "$ROOT/build/tile-sandbox.log"
grep -Fxq 'AUTHORIZED=1' "$ROOT/build/tile-sandbox.log"
grep -Fxq 'ENDPOINT=https://sandbox.zenodo.org/api/deposit/depositions' "$ROOT/build/tile-sandbox.log"
grep -Fxq 'ACTION=DRAFT_PRERESERVE_DOI' "$ROOT/build/tile-sandbox.log"
grep -q '^PUBLISH_BUNDLE_DRY_RUN: PASS stem=proof_carrying_physics_tile_compiler .*sums_verified=1 .*sandbox=1 draft=1$' "$ROOT/build/tile-sandbox.log"
echo "  tile_sandbox_dry_run PASS"
set +e
{ printf 'LIVE0'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_zenodo" >/dev/null
LRC="$?"
set -e
if [ "$LRC" -ne 67 ]; then
  echo "FAIL: Zenodo LIVE without explicit flag was not refused with rc=67 (got $LRC)" >&2
  exit 1
fi
echo "  zenodo_neg_ctrl_unconfirmed_live PASS rc=67"

"$ROOT/alphaxiv_bridge.sh" publish --publish --dry-run >/dev/null
set +e
{ printf 'PUBX0'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null
ARC="$?"
set -e
if [ "$ARC" -ne 67 ]; then
  echo "FAIL: alphaXiv PUBX without explicit flag was not refused with rc=67 (got $ARC)" >&2
  exit 1
fi
echo "  alphaxiv_neg_ctrl_unconfirmed_publish PASS rc=67"

"$ROOT/alphaxiv_bridge.sh" discard --discard --dry-run >/dev/null
set +e
{ printf 'DISC0'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null
DRC="$?"
set -e
if [ "$DRC" -ne 67 ]; then
  echo "FAIL: alphaXiv DISC without explicit flag was not refused with rc=67 (got $DRC)" >&2
  exit 1
fi
echo "  alphaxiv_neg_ctrl_unconfirmed_discard PASS rc=67"

echo "[6/6] Compiling formal PDF via tectonic (if installed) & checking the gate outputs..."
if command -v tectonic >/dev/null 2>&1; then
  # Render each new manuscript in isolation without changing its deposited PDF.
  for stem in omega_strand_congruence omega_immortal_wave1_kernel_omia artisan_symbolic_probes sorting_interval_counts weighted_batch_schedules replay_requests \
      ym_link_obstruction ym_transfer_windows ym_loop_shadows \
      qwen4_router_replay channel_retention; do
    (
      work=$(mktemp -d "$ROOT/build/article.XXXXXXXX")
      trap 'rm -rf "$work"' EXIT
      for item in datacenter_gpu_h2h_moe_122b_om2 "$stem"; do
        article="$ROOT/paper/$item.tex"
        {
          head -n 8 "$article"
          grep -F '\author{' "$article"
          grep -Fx -e '\maketitle' -e '\begin{abstract}' -e '\end{abstract}' "$article"
        } > "$work/$item.layout"
      done
      cmp "$work/datacenter_gpu_h2h_moe_122b_om2.layout" "$work/$stem.layout" || exit 1
      # Reproduce the creation time of each reviewed Discovery Collider PDF.
      case "$stem" in
        ym_link_obstruction) export SOURCE_DATE_EPOCH=1797244870 ;;
        ym_transfer_windows) export SOURCE_DATE_EPOCH=1797244900 ;;
        ym_loop_shadows) export SOURCE_DATE_EPOCH=1797244742 ;;
        qwen4_router_replay) export SOURCE_DATE_EPOCH=1797244799 ;;
        channel_retention) export SOURCE_DATE_EPOCH=1797245140 ;;
      esac
      tectonic --keep-logs --outdir "$work" "$ROOT/paper/$stem.tex" >/dev/null
      test -s "$work/$stem.pdf" && test -s "$work/$stem.log" || exit 1
      case "$stem" in
        qwen4_router_replay)
          # The deposited bytes and the TeX are fixed on every host. Two clean
          # arm64 Mac builds have the same page 3 horizontal spacing variation.
          # See replication/registry_replay_610/logs/position-audit.log.
          (cd "$ROOT/paper" && shasum -a 256 -c - <<'PIN'
f0c5e2a6cc083db6bf40bb842a29b8f8d6d6e18ab95c05c7231e6262324c0f4b  qwen4_router_replay.tex
260d9ddbd534044917575000bb02b764eeee413f1d9087117fd570e43e9a4872  qwen4_router_replay.pdf
PIN
          ) || exit 1
          if ! cmp -s "$work/$stem.pdf" "$ROOT/paper/$stem.pdf"; then
            test "$OS/$ARCH" = Darwin/arm64 || exit 1
            (cd "$work" && shasum -a 256 -c - <<'PIN'
131affd265c1590f94d232b451b95a822a23001eb6142efecc4643b5b1015346  qwen4_router_replay.pdf
PIN
            ) || exit 1
            echo "  qwen4_router_replay_pdf Darwin arm64 spacing variant verified"
          fi ;;
        ym_link_obstruction|ym_transfer_windows|ym_loop_shadows|channel_retention)
          cmp "$work/$stem.pdf" "$ROOT/paper/$stem.pdf" || exit 1 ;;
      esac
      if grep -F 'Overfull ' "$work/$stem.log" >/dev/null; then
        echo "FAIL: $stem exceeds a typesetting box" >&2
        exit 1
      fi
      case "$stem" in
        omega_strand_congruence) label=strand ;;
        omega_immortal_wave1_kernel_omia) label=reflection ;;
        artisan_symbolic_probes) label=artisan_probes ;;
        sorting_interval_counts) label=sort_intervals ;;
        weighted_batch_schedules) label=batch_schedules ;;
        replay_requests|qwen4_router_replay|channel_retention) label="$stem" ;;
        ym_link_obstruction|ym_transfer_windows|ym_loop_shadows) label="$stem" ;;
      esac
      echo "  ${label}_pdf PASS (Paper 591 layout, rebuilt, zero overfull boxes)"
    )
  done
  # The reported count comes from the same list as the build.
  (
    cd "$ROOT/paper" || exit 1
    set -- \
      paper.tex \
      vpvnp_audit.tex \
      silicon_collider.tex \
      pnp_witt_frontier.tex \
      pnp_quadrillion_cumulant.tex \
      omega_principia.tex \
      continuation_collider.tex \
      zero_c_edge_tls13.tex \
      driverless_smmu_vfio_gb10.tex \
      non_english_om2_droids.tex \
      wave_particle_loop.tex \
      bell_compression_collider.tex \
      clockfree_layers.tex \
      omega_trace_debugger.tex \
      clockfree_sorting_collider.tex \
      omega_pnp_debugger.tex \
      photon_pair_collider.tex \
      causal_lightcone_entropy.tex \
      lhc_silicon_collider.tex \
      point_of_failure_collider.tex \
      super_shannon_quantum_sorting.tex \
      quantum_circuit_decoherence_lookahead.tex \
      clockfree_lfp_hc.tex \
      subtour_elimination_lfp.tex \
      millennium_math_collider.tex \
      bsd_collider.tex \
      ultrametric_bipartite_collider.tex \
      open_kissing_collider.tex \
      bsd_cassels_tate_4selmer.tex \
      mcsp_witt_ghost_collider.tex \
      matmul4x4_hensel_collider.tex \
      su2_wilson_rg_tomography_collider.tex \
      bsd_noncm_murmuration_harmonics.tex \
      navier_stokes_biot_savart_collider.tex \
      asymmetric_bipartite_witt_collider.tex \
      ramsey_circulant_paley_collider.tex \
      bsd_cubic_twist_3selmer.tex \
      golomb_sidon_ruler_collider.tex \
      hadamard_williamson_collider.tex \
      van_der_waerden_schur_collider.tex \
      collatz_2adic_parity_cycle_collider.tex \
      pell_cf_class_number_collider.tex \
      mertens_chebyshev_prime_collider.tex \
      waring_sums_of_powers_collider.tex \
      partition_ramanujan_congruence_collider.tex \
      bsd_rank4_higher_derivatives.tex \
      discrete_quantum_tur_collider.tex \
      integer_welch_superposition_collider.tex \
      omega_million_uring_collider.tex \
      matmul_universal_lb.tex \
      hec_n6_seven_new_facet_orbits.tex \
      qec_stabilizer_world_records.tex \
      matmul_dyadic_world_records.tex \
      vpvnp_1pflop_collider.tex \
      vpvnp_frontier_extensions.tex \
      hec_n7_nine_new_facet_orbits.tex \
      substrate_intelligence_empirical_collider.tex \
      vpvnp_borda_hilbert_frontier.tex \
      andw_nine_cwc_world_records.tex \
      ips_boolean_bridge.tex \
      neural_timeless_om2_code_decoder.tex \
      valiant_rigidity_barriers.tex \
      cat0_metric_frontier.tex \
      riemann_jensen_debruijn_newman_collider.tex \
      smolensky_williams_ac0p.tex \
      yang_mills_crossover_canyon_collider.tex \
      hec_n8_five_new_facet_orbits.tex \
      flag_k7_matrix_lifting.tex \
      navier_stokes_dyadic_bkm_collider.tex \
      yang_mills_su3_mass_gap_collider.tex \
      gct_kronecker_spd_collider.tex \
      bsd_higher_rank_regulator_collider.tex \
      yang_mills_multi_scale_rg_transfer_collider.tex \
      monotone_kw_razborov_tardos_collider.tex \
      autocorr_sidon_sector_sdp.tex \
      hodge_algebraic_cycles_collider.tex \
      yang_mills_uv_asymptotic_freedom_collider.tex \
      pvsnp_algebrization_mcsp_barriers_collider.tex \
      abc_szpiro_ramanujan_satotate_collider.tex \
      pvsnp_proof_complexity_tfnp_collider.tex \
      collatz_syracuse_steiner_cycle_collider.tex \
      yang_mills_bpst_instanton_bogomolny_collider.tex \
      matmul_tensor_rank_and_lower_bound_breakthrough.tex \
      yang_mills_4d_closed_surface_canyon_breakthrough.tex \
      riemann_jensen_d4_d5_d6_high_shift_cert.tex \
      yang_mills_4d_su3_closed_surface_canyon_breakthrough.tex \
      navier_stokes_high_shell_blowup_cert.tex \
      boolean_multiplicative_complexity_exact_cert.tex \
      omega_singularity_fabric.tex \
      trillion_droid_om2_fabric.tex \
      hec_n8_deep_frontier_and_n9_first_orbit.tex \
      hec_n9_first_orbits.tex \
      fmm_zt_additions_collider.tex \
      brouwer_cwc_d12_world_records.tex \
      signed_difference_sets_29_world_records.tex \
      fmm_zt_additions_wave2_collider.tex \
      omzk01_goldilocks_fp2_stark.tex \
      labs_17_world_records_n228_268.tex \
      labs_16_world_records_n270_300.tex \
      omfhe01_rlwe_bfv_n4096_depth2.tex \
      butson_hadamard_bh46_bh74_6.tex \
      labs_14_world_records_n318_391.tex \
      omfhe02_rlwe_bfv_n8192_depth4.tex \
      labs_10_world_records_n204_537.tex \
      omzk03_labs234_fp2_stark.tex \
      butson_hadamard_bh122_6.tex \
      labs_8_world_records_n235_442.tex \
      omzk04_bh46_fp2_stark.tex \
      omfhe03_labs235_depth2_bfv.tex \
      can_ca333_t4_k24_v3_world_record.tex \
      labs_7_world_records_n528_586.tex \
      omzk05_bh122_fp2_stark.tex \
      omzk06_can333_fp2_stark.tex \
      omfhe04_rlwe_bfv_n16384_depth6.tex \
      butson_hadamard_bh202_6.tex \
      butson_hadamard_bh110_bh146_6.tex \
      can_ca270_t4_k18_v3_world_record.tex \
      omzk07_labs586_fp2_stark.tex \
      wormhole_world_network.tex \
      wormhole_cross_isa_dag.tex \
      wormhole_zk_fhe_world.tex \
      butson_hadamard_bh190_6.tex \
      can_ca887_t4_k23_v4_world_record.tex \
      labs_high_merit_n225_n226_world_records.tex \
      qls_six_maxcard_nonclassical_46_202.tex \
      labs_n108_n118_direct_beats.tex \
      butson_hadamard_bh242_6_nonkronecker.tex \
      qecc_252_228_5_and_general_bh_qls_laws.tex \
      pte10_eisenstein_ideal_world_record.tex \
      can_ca335_k25_ca336_k26_t4_v3_world_records.tex \
      qecc_252_210_7_d7_world_record.tex \
      pte10_zsqrt6_class_number2_pair.tex \
      pte10_zsqrt2_final_gap_world_record.tex \
      qecc_252_220_6_d6_world_record.tex \
      qecc_248_216_6_d6_world_record.tex \
      fmm_3x3x9_r63_cr207_world_record.tex \
      fmm_4x5x5_r76_cr251_world_record.tex \
      fmm_3x3x10_r69_cr258_world_record.tex \
      fmm_2x2xp_shared_u_quad_world_records.tex \
      qecc_248_208_7_d7_world_record.tex \
      qecc_252_204_8_d8_world_record.tex \
      fmm_2x3xp_hyperoctahedral_triple_records.tex \
      pte10_real_quadratic_pell_trio.tex \
      labs_17_world_records_n314_n588.tex \
      qecc_231_183_8_d8_world_record.tex \
      omega_genesis_v1.tex \
      can_t5_v3_ca904_ca770_world_records.tex \
      circulant_ramanujan_sos_certificates.tex \
      fmm_strict_rank_9x16x32_2685_world_records.tex \
      anti_subtour_chain_wall.tex \
      free_hcompat_2sat_v11.tex \
      ood_directed_tour_v12.tex \
      active_pipeline_invention_v13.tex \
      phase_transition_exact_bnb_v14.tex \
      blossom_snark_exact_bnb_v15.tex \
      single_portal_triangle_contraction_ce15.tex \
      brouwer_cwc_d12_wave2_world_records.tex \
      three_edge_cut_contraction_v16.tex \
      four_cut_transfer_cdcl_giants_v17.tex \
      asymmetric_tsp_chain_bounds_v18.tex \
      gap_gated_closed_atsp_v19.tex \
      ten_family_active_meta_invention_v20.tex \
      directed_hypohamiltonian_discovery_v21.tex
    for manuscript do
      tectonic "$manuscript" >/dev/null || exit 1
      test -s "${manuscript%.tex}.pdf" || exit 1
    done
    printf '  tectonic_pdf PASS (%s/%s from the batch list, separate article checks above)\n' "$#" "$#"
  ) || exit 1

else
  echo "  tectonic_pdf SKIPPED (tectonic not installed on this host)"
fi

(
  cd "$ROOT"
  shasum -a 256 \
    LICENSE NOTICE \
    verify_node.sh run_collider.sh TOOLCHAIN_PIN.sha256 papers.tsv docs/OM4D02.md \
    src/omsci_om4d02_defs.om src/omsci_om4d02_reader.om src/omsci_om4d02_collider.om \
    src/omsci_om4d02_obstructions.om src/omsci_om4d02_obstructions_publish.om \
    proofs/Om4d01Mind4dLaw.lean proofs/Om4d02Obstructions.lean proofs/Om4d02Obstructions.espec proofs/Om4d02Obstructions.omev \
    paper/om4d02_obstructions.omp paper/om4d02_obstructions.tex paper/om4d02_obstructions.pdf paper/om4d02_obstructions.zenodo.json paper/om4d02_obstructions.cff \
    receipts/omega_inspector_om4d02_obstructions_checks.md replication/om4d02_obstructions/INPUTS.sha256 \
    replication/om4d02_obstructions/chain.jsonl replication/om4d02_obstructions/*.log \
    src/omsci_omega_immortal_wave1_kernel_omia.om src/omsci_omega_immortal_wave1_kernel_omia_publish.om \
    proofs/ReflectionSupport.lean proofs/ReflectionSupport.espec proofs/ReflectionSupport.omev proofs/ReflectionSupport.omev2 \
    paper/omega_immortal_wave1_kernel_omia.omp paper/omega_immortal_wave1_kernel_omia.tex paper/omega_immortal_wave1_kernel_omia.pdf paper/omega_immortal_wave1_kernel_omia.cff paper/omega_immortal_wave1_kernel_omia.zenodo.json \
    receipts/omega_inspector_omega_immortal_wave1_kernel_omia_checks.md replication/omega_immortal_wave1_kernel_omia/INPUTS.sha256 \
    replication/omega_immortal_wave1_kernel_omia/chain.jsonl replication/omega_immortal_wave1_kernel_omia/*.log \
    src/omsci_artisan_symbolic_probes.om src/omsci_artisan_symbolic_probes_publish.om \
    src/omsci_sorting_interval_counts.om src/omsci_sorting_interval_counts_publish.om \
    src/omsci_weighted_batch_schedules.om src/omsci_weighted_batch_schedules_publish.om \
    src/omsci_qwen4_router_replay.om src/omsci_qwen4_router_replay_publish.om proofs/RouterReplay.lean \
    paper/qwen4_router_replay.omp paper/qwen4_router_replay.tex paper/qwen4_router_replay.pdf paper/qwen4_router_replay.cff paper/qwen4_router_replay.zenodo.json \
    receipts/omega_inspector_qwen4_router_replay_checks.md replication/qwen4_router_replay/INPUTS.sha256 replication/qwen4_router_replay/recount.om \
    replication/qwen4_router_replay/chain.jsonl replication/qwen4_router_replay/result.log replication/qwen4_router_replay/witness.log \
    src/omsci_channel_retention.om src/omsci_channel_retention_publish.om proofs/ChannelRetention.lean \
    paper/channel_retention.omp paper/channel_retention.tex paper/channel_retention.pdf paper/channel_retention.cff paper/channel_retention.zenodo.json \
    receipts/omega_inspector_channel_retention_checks.md replication/channel_retention/INPUTS.sha256 replication/channel_retention/recount.om \
    replication/channel_retention/chain.jsonl replication/channel_retention/result.log replication/channel_retention/witness.log \
    src/omsci_replay_requests.om src/omsci_replay_requests_publish.om \
    proofs/ArtisanProbes.lean proofs/ArtisanProbes.espec proofs/ArtisanProbes.omev proofs/ArtisanProbes.omev2 \
    proofs/IntervalCounts.lean proofs/IntervalCounts.espec proofs/IntervalCounts.omev proofs/IntervalCounts.omev2 \
    proofs/BatchSchedules.lean proofs/BatchSchedules.espec proofs/BatchSchedules.omev proofs/BatchSchedules.omev2 \
    proofs/ReplayRequests.lean proofs/ReplayRequests.espec proofs/ReplayRequests.omev proofs/ReplayRequests.omev2 \
    paper/artisan_symbolic_probes.omp paper/artisan_symbolic_probes.tex paper/artisan_symbolic_probes.pdf paper/artisan_symbolic_probes.cff paper/artisan_symbolic_probes.zenodo.json \
    paper/sorting_interval_counts.omp paper/sorting_interval_counts.tex paper/sorting_interval_counts.pdf paper/sorting_interval_counts.cff paper/sorting_interval_counts.zenodo.json \
    paper/weighted_batch_schedules.omp paper/weighted_batch_schedules.tex paper/weighted_batch_schedules.pdf paper/weighted_batch_schedules.cff paper/weighted_batch_schedules.zenodo.json \
    paper/replay_requests.omp paper/replay_requests.tex paper/replay_requests.pdf paper/replay_requests.cff paper/replay_requests.zenodo.json \
    receipts/omega_inspector_artisan_symbolic_probes_checks.md replication/artisan_symbolic_probes/INPUTS.sha256 \
    receipts/omega_inspector_sorting_interval_counts_checks.md replication/sorting_interval_counts/INPUTS.sha256 \
    receipts/omega_inspector_weighted_batch_schedules_checks.md replication/weighted_batch_schedules/INPUTS.sha256 \
    receipts/omega_inspector_replay_requests_checks.md replication/replay_requests/INPUTS.sha256 \
    replication/artisan_symbolic_probes/chain.jsonl replication/artisan_symbolic_probes/*.log \
    replication/sorting_interval_counts/chain.jsonl replication/sorting_interval_counts/*.log \
    replication/weighted_batch_schedules/chain.jsonl replication/weighted_batch_schedules/*.log \
    replication/replay_requests/chain.jsonl replication/replay_requests/*.log \
    replication/ym_studies/Methods.zip replication/ym_studies/citationGraph.om \
    src/omsci_ym_link_obstruction.om src/omsci_ym_link_obstruction_publish.om \
    proofs/PlaquetteUpdates.lean replication/ym_link_obstruction/formal/PlaquetteUpdatesReal.lean \
    paper/ym_link_obstruction.omp paper/ym_link_obstruction.tex paper/ym_link_obstruction.pdf paper/ym_link_obstruction.cff paper/ym_link_obstruction.zenodo.json \
    receipts/omega_inspector_ym_link_obstruction_checks.md replication/ym_link_obstruction/INPUTS.sha256 replication/ym_link_obstruction/chain.jsonl \
    replication/ym_link_obstruction/*.log replication/ym_link_obstruction/controls/*.log replication/ym_link_obstruction/native/*.zip \
    src/omsci_ym_transfer_windows.om src/omsci_ym_transfer_windows_publish.om \
    proofs/TransferWindows.lean replication/ym_transfer_windows/formal/TransferWindowsReal.lean \
    paper/ym_transfer_windows.omp paper/ym_transfer_windows.tex paper/ym_transfer_windows.pdf paper/ym_transfer_windows.cff paper/ym_transfer_windows.zenodo.json \
    receipts/omega_inspector_ym_transfer_windows_checks.md replication/ym_transfer_windows/INPUTS.sha256 replication/ym_transfer_windows/chain.jsonl \
    replication/ym_transfer_windows/*.log replication/ym_transfer_windows/controls/*.log replication/ym_transfer_windows/native/*.zip \
    src/omsci_ym_loop_shadows.om src/omsci_ym_loop_shadows_publish.om \
    proofs/LoopShadows.lean replication/ym_loop_shadows/formal/LoopShadowsReal.lean \
    paper/ym_loop_shadows.omp paper/ym_loop_shadows.tex paper/ym_loop_shadows.pdf paper/ym_loop_shadows.cff paper/ym_loop_shadows.zenodo.json \
    receipts/omega_inspector_ym_loop_shadows_checks.md replication/ym_loop_shadows/INPUTS.sha256 replication/ym_loop_shadows/chain.jsonl \
    replication/ym_loop_shadows/*.log replication/ym_loop_shadows/controls/*.log replication/ym_loop_shadows/native/*.zip \
    src/omsci_omega_conductor_zero_baseline_rank1.om src/omsci_omega_conductor_zero_baseline_rank1_publish.om \
    proofs/OmegaConductorZeroBaselineRank1Law.lean receipts/omega_inspector_omega_conductor_zero_baseline_rank1_checks.md \
    paper/omega_conductor_zero_baseline_rank1.* replication/omega_conductor_zero_baseline_rank1/*.log \
    paper/ym_*.publication.json \
    src/omsci_yang_series.om proofs/YangSeriesControls.lean \
    src/omsci_ym_score.om src/omsci_ym_score_publish.om src/su3_score_collider.om \
    proofs/YangScore.lean proofs/YangScoreRates.lean proofs/YangScoreControls.lean \
    paper/ym_score.omp paper/ym_score.tex paper/ym_score.pdf paper/ym_score.cff paper/ym_score.zenodo.json \
    experiments/yang_series/ym_score/score.wl \
    src/omsci_ym_support.om src/omsci_ym_support_publish.om src/su3_support_collider.om \
    proofs/YangSupport.lean proofs/YangSupportControls.lean \
    paper/ym_support.omp paper/ym_support.tex paper/ym_support.pdf paper/ym_support.cff paper/ym_support.zenodo.json \
    experiments/yang_series/ym_support/support.wl experiments/yang_series/ym_support/*.in \
    src/omsci_ym_volume.om src/omsci_ym_volume_publish.om src/su3_volume_collider.om \
    proofs/YangVolume.lean proofs/YangVolumeControls.lean \
    paper/ym_volume.omp paper/ym_volume.tex paper/ym_volume.pdf paper/ym_volume.cff paper/ym_volume.zenodo.json \
    experiments/yang_series/ym_volume/volume.wl experiments/yang_series/ym_volume/SU3VolumeRows.lean \
    src/su3_shift_collider.om proofs/YangRates.lean \
    src/omsci_ym_transfer_contraction_publish.om proofs/YangContraction.lean \
    paper/ym_transfer_contraction.omp paper/ym_transfer_contraction.tex paper/ym_transfer_contraction.pdf paper/ym_transfer_contraction.cff paper/ym_transfer_contraction.zenodo.json \
    src/omsci_ym_local_loop_publish.om proofs/YangLocalLoop.lean \
    paper/ym_local_loop.omp paper/ym_local_loop.tex paper/ym_local_loop.pdf paper/ym_local_loop.cff paper/ym_local_loop.zenodo.json \
    src/omsci_ym_plaquette_covariance_publish.om proofs/YangPlaquette.lean \
    paper/ym_plaquette_covariance.omp paper/ym_plaquette_covariance.tex paper/ym_plaquette_covariance.pdf paper/ym_plaquette_covariance.cff paper/ym_plaquette_covariance.zenodo.json \
    src/omsci_ym_sparse_gap_publish.om proofs/YangSparseGap.lean \
    paper/ym_sparse_gap.omp paper/ym_sparse_gap.tex paper/ym_sparse_gap.pdf paper/ym_sparse_gap.cff paper/ym_sparse_gap.zenodo.json \
    src/omsci_ym_thermal_gram_publish.om proofs/YangThermalGram.lean \
    paper/ym_thermal_gram.omp paper/ym_thermal_gram.tex paper/ym_thermal_gram.pdf paper/ym_thermal_gram.cff paper/ym_thermal_gram.zenodo.json \
    src/omsci_ym_three_archives_publish.om proofs/YangThreeArchives.lean \
    paper/ym_three_archives.omp paper/ym_three_archives.tex paper/ym_three_archives.pdf paper/ym_three_archives.cff paper/ym_three_archives.zenodo.json \
    experiments/yang_series/*.txt experiments/yang_series/*.packet \
    proofs/YangDelayExample.lean receipts/omega_inspector_ym_*_checks.md \
    experiments/yang_series/ym_*/REPRODUCE.md \
    src/omsci_core.om src/omsci_publish.om src/omsci_zenodo.om src/omsci_alphaxiv.om \
    src/omsci_vpvnp_audit.om src/omsci_vpvnp_publish.om \
    src/omsci_collider.om src/omsci_collider_20core.om src/omsci_collider_publish.om \
    src/omsci_pnp_m7.om src/omsci_pnp_m7_20core.om src/omsci_pnp_publish.om \
    src/omsci_pnp_m8.om src/omsci_pnp_m8_20core.om src/omsci_pnp_m8_publish.om \
    src/omsci_principia.om src/omsci_principia_publish.om \
    src/omsci_continuations.om src/omsci_continuations_20core.om src/omsci_continuations_publish.om \
    src/omsci_edge_tls.om src/omsci_edge_tls_publish.om \
    src/omsci_vfio_gb10.om src/omsci_vfio_gb10_publish.om \
    src/omsci_droids_om2.om src/omsci_droids_om2_publish.om \
    src/omsci_clockfree_ctrl.om src/omsci_clockfree_pipe_test.om \
    src/omsci_wave_particle_loop.om src/omsci_wave_particle_loop_publish.om \
    src/omsci_bell_compression.om src/omsci_bell_collider.om src/omsci_bell_collider_publish.om \
    src/omsci_clockfree_layers.om src/omsci_clockfree_layers_publish.om \
    src/omega_trace.om src/omsci_omega_trace_publish.om \
    src/omsci_poset_collider.om src/omsci_poset_collider_20core.om src/omsci_poset_collider_publish.om \
    src/omega_pnp.om src/omsci_omega_pnp_publish.om \
    src/omsci_photon_collider.om src/omsci_photon_collider_20core.om src/omsci_photon_collider_publish.om \
    src/omsci_lightcone_entropy.om src/omsci_lightcone_entropy_20core.om src/omsci_lightcone_entropy_publish.om \
    src/omega_lhc.om src/omsci_lhc_collider_20core.om src/omsci_lhc_collider_publish.om \
    src/omsci_failure_collider.om src/omsci_failure_collider_20core.om src/omsci_failure_collider_publish.om \
    src/omsci_quantum_sorting.om src/omsci_quantum_sorting_publish.om \
    src/omsci_qcircuit_lookahead.om src/omsci_qcircuit_lookahead_20core.om src/omsci_qcircuit_lookahead_publish.om \
    src/omsci_clockfree_lfp_hc.om src/omsci_clockfree_lfp_hc_publish.om \
    src/omsci_subtour_lfp.om src/omsci_subtour_lfp_publish.om \
    src/omsci_millennium_collider.om src/omsci_millennium_collider_publish.om \
    src/omsci_bsd_collider.om src/omsci_bsd_collider_publish.om src/omsci_bsd_20core.om src/omsci_bsd_deep_20core.om src/omsci_bsd_noncm_crevices.om src/omsci_bsd_sm121_gemm.om \
    src/omsci_ultrametric_bipartite.om src/omsci_ultrametric_bipartite_20core.om src/omsci_ultrametric_bipartite_sm121_gemm.om src/omsci_ultrametric_bipartite_publish.om \
    src/omsci_open_kissing_collider.om src/omsci_open_kissing_sm121_gemm.om src/omsci_open_kissing_publish.om \
    src/omsci_bsd_cassels_tate_4selmer.om src/omsci_bsd_cassels_tate_4selmer_publish.om \
    src/omsci_bsd_noncm_murmuration_harmonics.om src/omsci_bsd_noncm_murmuration_harmonics_20core.om src/omsci_bsd_noncm_murmuration_harmonics_publish.om \
    src/omsci_mcsp_witt_ghost.om src/omsci_mcsp_witt_ghost_20core.om src/omsci_mcsp_witt_ghost_sm121_gemm.om src/omsci_mcsp_witt_ghost_publish.om \
    src/omsci_matmul4x4_hensel.om src/omsci_matmul4x4_hensel_20core.om src/omsci_matmul4x4_sm121_gemm.om src/omsci_matmul4x4_hensel_publish.om \
    src/omsci_su2_wilson_rg_tomography.om src/omsci_su2_wilson_rg_20core.om src/omsci_su2_wilson_rg_sm121_gemm.om src/omsci_su2_wilson_rg_publish.om \
    src/omsci_navier_stokes_biot_savart.om src/omsci_navier_stokes_biot_savart_20core.om src/omsci_navier_stokes_biot_savart_sm121_gemm.om src/omsci_navier_stokes_biot_savart_publish.om \
    src/omsci_asymmetric_bipartite_witt.om src/omsci_asymmetric_bipartite_witt_20core.om src/omsci_asymmetric_bipartite_sm121_gemm.om src/omsci_asymmetric_bipartite_publish.om \
    src/omsci_ramsey_circulant_paley.om src/omsci_ramsey_circulant_paley_20core.om src/omsci_ramsey_circulant_sm121_gemm.om src/omsci_ramsey_circulant_publish.om \
    src/omsci_bsd_cubic_twist_3selmer.om src/omsci_bsd_cubic_twist_3selmer_20core.om src/omsci_bsd_cubic_twist_3selmer_publish.om \
    src/omsci_golomb_sidon_ruler.om src/omsci_golomb_sidon_20core.om src/omsci_golomb_sidon_sm121_gemm.om src/omsci_golomb_sidon_publish.om \
    src/omsci_hadamard_williamson.om src/omsci_hadamard_williamson_20core.om src/omsci_hadamard_williamson_sm121_gemm.om src/omsci_hadamard_williamson_publish.om \
    src/omsci_vdw_schur_collider.om src/omsci_vdw_schur_20core.om src/omsci_vdw_schur_sm121_gemm.om src/omsci_vdw_schur_publish.om \
    src/omsci_collatz_2adic_cycle.om src/omsci_collatz_2adic_cycle_20core.om src/omsci_collatz_2adic_sm121_gemm.om src/omsci_collatz_2adic_publish.om \
    src/omsci_abc_frey_szpiro_bsd_collider.om src/omsci_abc_frey_szpiro_bsd_collider_20core.om src/omsci_abc_frey_szpiro_bsd_collider_publish.om \
    src/omsci_pell_cf_class_number.om src/omsci_pell_cf_class_number_20core.om src/omsci_pell_cf_sm121_gemm.om src/omsci_pell_cf_publish.om \
    src/omsci_mertens_chebyshev_prime.om src/omsci_mertens_chebyshev_20core.om src/omsci_mertens_chebyshev_sm121_gemm.om src/omsci_mertens_chebyshev_publish.om \
    src/omsci_waring_sums_of_powers.om src/omsci_waring_sums_of_powers_20core.om src/omsci_waring_sums_sm121_gemm.om src/omsci_waring_sums_publish.om \
    src/omsci_partition_ramanujan.om src/omsci_partition_ramanujan_20core.om src/omsci_partition_ramanujan_sm121_gemm.om src/omsci_partition_ramanujan_publish.om \
    src/omsci_bsd_rank4_higher_derivatives.om src/omsci_bsd_rank4_higher_derivatives_20core.om src/omsci_bsd_rank4_higher_derivatives_publish.om \
    src/omsci_library_gen.om sync_library.sh \
    docs/index.html docs/owl-library.css docs/library.json \
    proofs/OmsciSoundness.lean proofs/VpVnpAuditControls.lean proofs/SiliconCollider.lean proofs/PnpWittBarrier.lean proofs/PnpCumulantObstr.lean proofs/OmegaPrincipia.lean proofs/ContinuationCollider.lean proofs/ZeroCEdgeTls.lean proofs/DriverlessVfioGb10.lean proofs/NonEnglishDroids.lean proofs/WaveParticleLoop.lean proofs/BellCompression.lean proofs/ClockFreeLayers.lean proofs/OmegaTraceDebugger.lean proofs/ClockFreeSorting.lean proofs/OmegaPnpDebugger.lean proofs/PhotonPairCollider.lean proofs/CausalLightconeEntropy.lean proofs/LhcCollider.lean proofs/PointOfFailureCollider.lean proofs/SuperShannonQuantumSorting.lean proofs/QuantumCircuitDecoherenceLookahead.lean \
    receipts/wolfram_collider_checks.md receipts/wolfram_pnp_frontier_checks.md receipts/wolfram_pnp_m8_cumulant_checks.md receipts/wolfram_omega_principia_checks.md receipts/wolfram_continuation_collider_checks.md receipts/wolfram_retrospective_inventions_checks.md receipts/wolfram_wave_particle_loop_checks.md receipts/wolfram_bell_compression_checks.md receipts/wolfram_clockfree_layers_checks.md receipts/wolfram_omega_trace_checks.md receipts/wolfram_clockfree_sorting_checks.md receipts/wolfram_omega_pnp_checks.md receipts/wolfram_photon_pair_collider_checks.md receipts/wolfram_lightcone_entropy_checks.md receipts/wolfram_lhc_collider_checks.md receipts/wolfram_failure_collider_checks.md receipts/wolfram_quantum_sorting_checks.md receipts/wolfram_qcircuit_lookahead_checks.md \
    gate.sh publish_zenodo.sh publish_bundle.sh alphaxiv_bridge.sh \
    paper/inaugural.omp paper/paper.tex paper/.zenodo.json paper/CITATION.cff \
    paper/vpvnp_audit.omp paper/vpvnp_audit.tex paper/vpvnp_audit.zenodo.json \
    paper/silicon_collider.omp paper/silicon_collider.tex paper/silicon_collider.zenodo.json \
    paper/pnp_witt_frontier.omp paper/pnp_witt_frontier.tex paper/pnp_witt_frontier.zenodo.json \
    paper/pnp_quadrillion_cumulant.omp paper/pnp_quadrillion_cumulant.tex paper/pnp_quadrillion_cumulant.zenodo.json \
    paper/omega_principia.omp paper/omega_principia.tex paper/omega_principia.zenodo.json paper/omega_principia.cff \
    paper/continuation_collider.omp paper/continuation_collider.tex paper/continuation_collider.zenodo.json paper/continuation_collider.cff \
    paper/zero_c_edge_tls13.omp paper/zero_c_edge_tls13.tex paper/zero_c_edge_tls13.zenodo.json paper/zero_c_edge_tls13.cff \
    paper/driverless_smmu_vfio_gb10.omp paper/driverless_smmu_vfio_gb10.tex paper/driverless_smmu_vfio_gb10.zenodo.json paper/driverless_smmu_vfio_gb10.cff \
    paper/non_english_om2_droids.omp paper/non_english_om2_droids.tex paper/non_english_om2_droids.zenodo.json paper/non_english_om2_droids.cff \
    paper/wave_particle_loop.omp paper/wave_particle_loop.tex paper/wave_particle_loop.zenodo.json paper/wave_particle_loop.cff \
    paper/bell_compression_collider.omp paper/bell_compression_collider.tex paper/bell_compression_collider.zenodo.json paper/bell_compression_collider.cff \
    paper/clockfree_layers.omp paper/clockfree_layers.tex paper/clockfree_layers.zenodo.json paper/clockfree_layers.cff \
    paper/omega_trace_debugger.omp paper/omega_trace_debugger.tex paper/omega_trace_debugger.zenodo.json paper/omega_trace_debugger.cff \
    paper/clockfree_sorting_collider.omp paper/clockfree_sorting_collider.tex paper/clockfree_sorting_collider.zenodo.json paper/clockfree_sorting_collider.cff \
    paper/omega_pnp_debugger.omp paper/omega_pnp_debugger.tex paper/omega_pnp_debugger.zenodo.json paper/omega_pnp_debugger.cff \
    paper/photon_pair_collider.omp paper/photon_pair_collider.tex paper/photon_pair_collider.zenodo.json paper/photon_pair_collider.cff \
    paper/causal_lightcone_entropy.omp paper/causal_lightcone_entropy.tex paper/causal_lightcone_entropy.zenodo.json paper/causal_lightcone_entropy.cff \
    paper/lhc_silicon_collider.omp paper/lhc_silicon_collider.tex paper/lhc_silicon_collider.zenodo.json paper/lhc_silicon_collider.cff \
    paper/point_of_failure_collider.omp paper/point_of_failure_collider.tex paper/point_of_failure_collider.zenodo.json paper/point_of_failure_collider.cff \
    paper/super_shannon_quantum_sorting.omp paper/super_shannon_quantum_sorting.tex paper/super_shannon_quantum_sorting.zenodo.json paper/super_shannon_quantum_sorting.cff \
    paper/quantum_circuit_decoherence_lookahead.omp paper/quantum_circuit_decoherence_lookahead.tex paper/quantum_circuit_decoherence_lookahead.zenodo.json paper/quantum_circuit_decoherence_lookahead.cff \
    proofs/ClockFreeLfpHc.lean receipts/wolfram_clockfree_lfp_hc_checks.md \
    paper/clockfree_lfp_hc.omp paper/clockfree_lfp_hc.tex paper/clockfree_lfp_hc.zenodo.json paper/clockfree_lfp_hc.cff \
    proofs/SubtourEliminationLfp.lean receipts/wolfram_subtour_lfp_checks.md \
    paper/subtour_elimination_lfp.omp paper/subtour_elimination_lfp.tex paper/subtour_elimination_lfp.zenodo.json paper/subtour_elimination_lfp.cff \
    proofs/MillenniumMathCollider.lean \
    paper/millennium_math_collider.omp paper/millennium_math_collider.tex paper/millennium_math_collider.zenodo.json paper/millennium_math_collider.cff \
    proofs/BsdCollider.lean receipts/bsd_collider_receipt.md receipts/bsd_deep_10min.txt \
    paper/bsd_collider.omp paper/bsd_collider.tex paper/bsd_collider.zenodo.json paper/bsd_collider.cff \
    proofs/UltrametricBipartiteLaw.lean \
    paper/ultrametric_bipartite_collider.omp paper/ultrametric_bipartite_collider.tex paper/ultrametric_bipartite_collider.zenodo.json paper/ultrametric_bipartite_collider.cff \
    proofs/OpenKissingDuality.lean \
    paper/open_kissing_collider.omp paper/open_kissing_collider.tex paper/open_kissing_collider.zenodo.json paper/open_kissing_collider.cff \
    proofs/BsdCasselsTate4Selmer.lean receipts/bsd_cassels_tate_4selmer_receipt.md \
    paper/bsd_cassels_tate_4selmer.omp paper/bsd_cassels_tate_4selmer.tex paper/bsd_cassels_tate_4selmer.zenodo.json paper/bsd_cassels_tate_4selmer.cff \
    proofs/McspWittGhostLaw.lean \
    paper/mcsp_witt_ghost_collider.omp paper/mcsp_witt_ghost_collider.tex paper/mcsp_witt_ghost_collider.zenodo.json paper/mcsp_witt_ghost_collider.cff \
    proofs/Matmul4x4HenselLaw.lean \
    paper/matmul4x4_hensel_collider.omp paper/matmul4x4_hensel_collider.tex paper/matmul4x4_hensel_collider.zenodo.json paper/matmul4x4_hensel_collider.cff \
    proofs/Su2WilsonRgTomographyLaw.lean \
    paper/su2_wilson_rg_tomography_collider.omp paper/su2_wilson_rg_tomography_collider.tex paper/su2_wilson_rg_tomography_collider.zenodo.json paper/su2_wilson_rg_tomography_collider.cff \
    proofs/BsdNoncmMurmurations.lean receipts/bsd_noncm_murmuration_harmonics_receipt.md receipts/bsd_noncm_20core_run.txt \
    paper/bsd_noncm_murmuration_harmonics.omp paper/bsd_noncm_murmuration_harmonics.tex paper/bsd_noncm_murmuration_harmonics.zenodo.json paper/bsd_noncm_murmuration_harmonics.cff \
    proofs/NavierStokesBiotSavartLaw.lean \
    paper/navier_stokes_biot_savart_collider.omp paper/navier_stokes_biot_savart_collider.tex paper/navier_stokes_biot_savart_collider.zenodo.json paper/navier_stokes_biot_savart_collider.cff \
    proofs/AsymmetricBipartiteWittLaw.lean \
    paper/asymmetric_bipartite_witt_collider.omp paper/asymmetric_bipartite_witt_collider.tex paper/asymmetric_bipartite_witt_collider.zenodo.json paper/asymmetric_bipartite_witt_collider.cff \
    proofs/RamseyCirculantPaleyLaw.lean \
    paper/ramsey_circulant_paley_collider.omp paper/ramsey_circulant_paley_collider.tex paper/ramsey_circulant_paley_collider.zenodo.json paper/ramsey_circulant_paley_collider.cff \
    proofs/BsdCubicTwist3Selmer.lean receipts/bsd_cubic_twist_3selmer_receipt.md receipts/bsd_cubic_twist_20core_run.txt \
    paper/bsd_cubic_twist_3selmer.omp paper/bsd_cubic_twist_3selmer.tex paper/bsd_cubic_twist_3selmer.zenodo.json paper/bsd_cubic_twist_3selmer.cff \
    proofs/GolombSidonRulerLaw.lean \
    paper/golomb_sidon_ruler_collider.omp paper/golomb_sidon_ruler_collider.tex paper/golomb_sidon_ruler_collider.zenodo.json paper/golomb_sidon_ruler_collider.cff \
    proofs/HadamardWilliamsonLaw.lean \
    paper/hadamard_williamson_collider.omp paper/hadamard_williamson_collider.tex paper/hadamard_williamson_collider.zenodo.json paper/hadamard_williamson_collider.cff \
    proofs/VanDerWaerdenSchurLaw.lean \
    paper/van_der_waerden_schur_collider.omp paper/van_der_waerden_schur_collider.tex paper/van_der_waerden_schur_collider.zenodo.json paper/van_der_waerden_schur_collider.cff \
    proofs/Collatz2AdicParityCycleLaw.lean \
    paper/collatz_2adic_parity_cycle_collider.omp paper/collatz_2adic_parity_cycle_collider.tex paper/collatz_2adic_parity_cycle_collider.zenodo.json paper/collatz_2adic_parity_cycle_collider.cff \
    proofs/AbcFreySzpiroCollider.lean receipts/abc_frey_szpiro_bsd_collider_receipt.md receipts/abc_frey_szpiro_bsd_20core_run.txt \
    paper/abc_frey_szpiro_bsd_collider.omp paper/abc_frey_szpiro_bsd_collider.tex paper/abc_frey_szpiro_bsd_collider.zenodo.json paper/abc_frey_szpiro_bsd_collider.cff \
    proofs/PellCfClassNumberLaw.lean \
    paper/pell_cf_class_number_collider.omp paper/pell_cf_class_number_collider.tex paper/pell_cf_class_number_collider.zenodo.json paper/pell_cf_class_number_collider.cff \
    proofs/MertensChebyshevPrimeLaw.lean \
    paper/mertens_chebyshev_prime_collider.omp paper/mertens_chebyshev_prime_collider.tex paper/mertens_chebyshev_prime_collider.zenodo.json paper/mertens_chebyshev_prime_collider.cff \
    proofs/WaringSumsOfPowersLaw.lean \
    paper/waring_sums_of_powers_collider.omp paper/waring_sums_of_powers_collider.tex paper/waring_sums_of_powers_collider.zenodo.json paper/waring_sums_of_powers_collider.cff \
    proofs/PartitionRamanujanLaw.lean \
    paper/partition_ramanujan_congruence_collider.omp paper/partition_ramanujan_congruence_collider.tex paper/partition_ramanujan_congruence_collider.zenodo.json paper/partition_ramanujan_congruence_collider.cff \
    proofs/BsdRank4HigherDerivatives.lean receipts/bsd_rank4_higher_derivatives_receipt.md receipts/bsd_rank4_20core_run.txt \
    paper/bsd_rank4_higher_derivatives.omp paper/bsd_rank4_higher_derivatives.tex paper/bsd_rank4_higher_derivatives.zenodo.json paper/bsd_rank4_higher_derivatives.cff \
    docs/owl-search.js \
    src/omsci_timeless_wdw_collider.om src/omsci_timeless_wdw_sm121_1pflop.om src/omsci_timeless_wdw_publish.om \
    proofs/TimelessWheelerDeWittLaw.lean receipts/timeless_wdw_gb10_1pflop.txt \
    paper/timeless_wheeler_dewitt_clock_collider.omp paper/timeless_wheeler_dewitt_clock_collider.tex paper/timeless_wheeler_dewitt_clock_collider.zenodo.json paper/timeless_wheeler_dewitt_clock_collider.cff \
    src/omsci_timeless_shape_regge_collider.om src/omsci_timeless_shape_sm121_1pflop.om src/omsci_timeless_shape_regge_publish.om \
    proofs/TimelessShapeReggeLaw.lean receipts/timeless_shape_gb10_1pflop.txt \
    paper/timeless_shape_dynamics_regge_collider.omp paper/timeless_shape_dynamics_regge_collider.tex paper/timeless_shape_dynamics_regge_collider.zenodo.json paper/timeless_shape_dynamics_regge_collider.cff \
    src/omsci_timeless_holographic_collider.om src/omsci_timeless_holographic_sm121_1pflop.om src/omsci_timeless_holographic_publish.om \
    proofs/TimelessHolographicSpaceLaw.lean receipts/timeless_holographic_gb10_1pflop.txt \
    paper/timeless_holographic_entanglement_space_collider.omp paper/timeless_holographic_entanglement_space_collider.tex paper/timeless_holographic_entanglement_space_collider.zenodo.json paper/timeless_holographic_entanglement_space_collider.cff \
    src/omsci_timeless_unified_collider.om src/omsci_timeless_unified_sm121_1pflop.om src/omsci_timeless_unified_publish.om \
    proofs/TimelessUnifiedIntelligenceLaw.lean receipts/timeless_unified_gb10_1pflop.txt \
    paper/timeless_unified_action_intelligence_collider.omp paper/timeless_unified_action_intelligence_collider.tex paper/timeless_unified_action_intelligence_collider.zenodo.json paper/timeless_unified_action_intelligence_collider.cff \
    receipts/timeless_space_campaign_receipt.md \
    src/omsci_vfio_v3_stress.om \
    src/omsci_timeless_relax_ai_collider.om src/omsci_timeless_relax_ai_20core.om src/omsci_timeless_relax_ai_sm121_1pflop.om src/omsci_timeless_relax_ai_publish.om \
    src/omsci_holographic_cone_n6_collider.om src/omsci_holographic_cone_n6_20core.om src/omsci_holographic_cone_n6_sm121_1pflop.om src/omsci_holographic_cone_n6_publish.om \
    proofs/TimelessConstraintSolverLaw.lean proofs/HolographicConeN6Law.lean \
    paper/timeless_constraint_relaxation_ai_collider.omp paper/timeless_constraint_relaxation_ai_collider.tex paper/timeless_constraint_relaxation_ai_collider.pdf paper/timeless_constraint_relaxation_ai_collider.zenodo.json paper/timeless_constraint_relaxation_ai_collider.CITATION.cff \
    paper/holographic_cone_n5_n6_gb10_collider.omp paper/holographic_cone_n5_n6_gb10_collider.tex paper/holographic_cone_n5_n6_gb10_collider.pdf paper/holographic_cone_n5_n6_gb10_collider.zenodo.json paper/holographic_cone_n5_n6_gb10_collider.CITATION.cff \
    receipts/vfio_v3_anti_wedge_stress.txt \
    receipts/timeless_relax_ai_20core.txt receipts/timeless_relax_ai_gb10_1pflop.txt \
    receipts/holographic_cone_n6_20core.txt receipts/holographic_cone_n6_gb10_1pflop.txt \
    src/omsci_discrete_quantum_tur_collider.om src/omsci_discrete_quantum_tur_collider_publish.om \
    proofs/DiscreteQuantumTurLaw.lean receipts/wolfram_discrete_quantum_tur_collider_checks.md \
    paper/discrete_quantum_tur_collider.omp paper/discrete_quantum_tur_collider.tex paper/discrete_quantum_tur_collider.zenodo.json paper/discrete_quantum_tur_collider.cff \
    src/omsci_integer_welch_superposition_collider.om src/omsci_integer_welch_superposition_collider_publish.om \
    proofs/IntegerWelchSuperpositionLaw.lean receipts/wolfram_integer_welch_superposition_collider_checks.md \
    paper/integer_welch_superposition_collider.omp paper/integer_welch_superposition_collider.tex paper/integer_welch_superposition_collider.zenodo.json paper/integer_welch_superposition_collider.cff \
    README.md RECEIPT.md \
    src/omsci_timeless_real_decoder.om src/omsci_timeless_real_decoder_20core.om src/omsci_timeless_real_decoder_sm121_1pflop.om src/omsci_timeless_real_decoder_publish.om \
    proofs/TimelessRealDecoderLaw.lean receipts/timeless_real_decoder_20core.txt receipts/timeless_real_decoder_gb10_1pflop.txt \
    paper/timeless_block_ai_real_decoder.omp paper/timeless_block_ai_real_decoder.tex paper/timeless_block_ai_real_decoder.pdf paper/timeless_block_ai_real_decoder.zenodo.json paper/timeless_block_ai_real_decoder.CITATION.cff \
    src/omsci_complete_n5_n6_collider.om src/omsci_complete_n5_n6_20core.om src/omsci_complete_n5_n6_sm121_1pflop.om src/omsci_complete_n5_n6_publish.om \
    proofs/CompleteN5OpenN6ConeLaw.lean receipts/complete_n5_n6_20core.txt receipts/complete_n5_n6_gb10_1pflop.txt \
    paper/complete_n5_open_n6_holographic_cone_collider.omp paper/complete_n5_open_n6_holographic_cone_collider.tex paper/complete_n5_open_n6_holographic_cone_collider.pdf paper/complete_n5_open_n6_holographic_cone_collider.zenodo.json paper/complete_n5_open_n6_holographic_cone_collider.CITATION.cff \
    src/omsci_omega_million_uring.om src/omsci_omega_million_uring_publish.om \
    proofs/OmegaMillionUringLaw.lean receipts/wolfram_omega_million_uring_checks.md \
    paper/omega_million_uring_collider.omp paper/omega_million_uring_collider.tex paper/omega_million_uring_collider.pdf paper/omega_million_uring_collider.zenodo.json paper/omega_million_uring_collider.cff \
    src/omsci_matmul_universal_lb.om src/omsci_matmul_universal_lb_witness.om src/omsci_matmul_universal_lb_publish.om \
    proofs/MatmulUniversalLB/MatmulLB.lean proofs/MatmulUniversalLB/lakefile.toml proofs/MatmulUniversalLB/lean-toolchain proofs/MatmulUniversalLB/lake-manifest.json \
    proofs/MatmulUniversalLB/MatmulLB/Defs.lean proofs/MatmulUniversalLB/MatmulLB/StrongNorm.lean proofs/MatmulUniversalLB/MatmulLB/SkewAug.lean proofs/MatmulUniversalLB/MatmulLB/MasterBound.lean proofs/MatmulUniversalLB/MatmulLB/Main.lean \
    receipts/wolfram_matmul_universal_lb_checks.md \
    paper/matmul_universal_lb.omp paper/matmul_universal_lb.tex paper/matmul_universal_lb.pdf paper/matmul_universal_lb.zenodo.json paper/matmul_universal_lb.CITATION.cff paper/matmul_universal_lb.publication.json \
    src/omsci_hec_n6_seven_new_facet_orbits.om src/omsci_hec6_ridge_hunter.om src/omsci_hec_contraction_prover.om src/omsci_hec_n6_seven_new_facet_orbits_publish.om \
    proofs/HecN6SevenFacets/HECArbitraryGraph.lean proofs/HecN6SevenFacets/HEC6WitnessGraphs.lean \
    proofs/HecN6SevenFacets/NewHEC6Facet_1.lean proofs/HecN6SevenFacets/NewHEC6Facet_2.lean proofs/HecN6SevenFacets/NewHEC6Facet_3.lean proofs/HecN6SevenFacets/NewHEC6Facet_4.lean proofs/HecN6SevenFacets/NewHEC6Facet_5.lean proofs/HecN6SevenFacets/NewHEC6Facet_6.lean proofs/HecN6SevenFacets/NewHEC6Facet_7.lean \
    receipts/wolfram_hec_n6_seven_new_facet_orbits_checks.md \
    paper/hec_n6_seven_new_facet_orbits.omp paper/hec_n6_seven_new_facet_orbits.tex paper/hec_n6_seven_new_facet_orbits.pdf paper/hec_n6_seven_new_facet_orbits.zenodo.json paper/hec_n6_seven_new_facet_orbits.CITATION.cff paper/hec_n6_seven_new_facet_orbits.publication.json \
    src/omsci_qec_stabilizer_world_records.om src/omsci_qec_expurgate.om src/omsci_qec_expurgate_hc.om src/omsci_qec_expurgate_d5_256.om src/omsci_qec_stabilizer_world_records_publish.om \
    proofs/QecStabilizerRecords/QECSoundness.lean proofs/QecStabilizerRecords/QECSoundnessD5.lean proofs/QecStabilizerRecords/QECExactDist.lean \
    proofs/QecStabilizerRecords/QEC101_68_7_Def.lean proofs/QecStabilizerRecords/QEC101_68_7_Cert.lean proofs/QecStabilizerRecords/stabilizers_101_68_7.log \
    proofs/QecStabilizerRecords/QEC104_71_7_Def.lean proofs/QecStabilizerRecords/QEC104_71_7_Cert.lean proofs/QecStabilizerRecords/stabilizers_104_71_7.log \
    proofs/QecStabilizerRecords/QEC244_218_5_Def.lean proofs/QecStabilizerRecords/QEC244_218_5_Cert.lean proofs/QecStabilizerRecords/stabilizers_244_218_5.log \
    proofs/QecStabilizerRecords/REPRODUCE.md \
    receipts/wolfram_qec_stabilizer_world_records_checks.md \
    paper/qec_stabilizer_world_records.omp paper/qec_stabilizer_world_records.tex paper/qec_stabilizer_world_records.pdf paper/qec_stabilizer_world_records.zenodo.json paper/qec_stabilizer_world_records.CITATION.cff paper/qec_stabilizer_world_records.publication.json \
    src/omsci_matmul_dyadic_world_records.om src/omsci_matmul_oblique_v4.om src/omsci_matmul_dyadic_world_records_publish.om \
    proofs/MatmulDyadicRecords/MatMulUBSoundness.lean proofs/MatmulDyadicRecords/MatMulUBSparse.lean proofs/MatmulDyadicRecords/MatMulUBGMP.lean \
    proofs/MatmulDyadicRecords/MatMul_6_15_17_R978.lean proofs/MatmulDyadicRecords/MatMul_9_21_23_R2486.lean \
    proofs/MatmulDyadicRecords/6x15x17_m978_certified.json.gz proofs/MatmulDyadicRecords/9x21x23_m2486_certified.json.gz \
    proofs/MatmulDyadicRecords/REPRODUCE.md \
    receipts/wolfram_matmul_dyadic_world_records_checks.md \
    paper/matmul_dyadic_world_records.omp paper/matmul_dyadic_world_records.tex paper/matmul_dyadic_world_records.pdf paper/matmul_dyadic_world_records.zenodo.json paper/matmul_dyadic_world_records.CITATION.cff paper/matmul_dyadic_world_records.publication.json \
    src/omsci_vpvnp_collider.om src/omsci_vpvnp_sm121_1pflop.om src/omsci_vpvnp_1pflop_collider_publish.om \
    proofs/VpVnpColliderLaw.lean \
    receipts/vpvnp_1pflop_collider_receipt.md receipts/wolfram_vpvnp_collider_checks.md \
    paper/vpvnp_1pflop_collider.omp paper/vpvnp_1pflop_collider.tex paper/vpvnp_1pflop_collider.pdf paper/vpvnp_1pflop_collider.zenodo.json paper/vpvnp_1pflop_collider.CITATION.cff paper/vpvnp_1pflop_collider.publication.json \
    src/omsci_vpvnp_frontier_ext.om src/omsci_vpvnp_frontier_sm121_1pflop.om src/omsci_vpvnp_frontier_extensions_publish.om \
    proofs/VpVnpFrontierExtensionsLaw.lean \
    experiments/vpvnp_frontier_extensions/ExtensionChallenge.lean experiments/vpvnp_frontier_extensions/ExtensionSolution.lean experiments/vpvnp_frontier_extensions/comparator.json \
    receipts/vpvnp_frontier_extensions_receipt.md receipts/wolfram_vpvnp_frontier_extensions.md \
    paper/vpvnp_frontier_extensions.omp paper/vpvnp_frontier_extensions.tex paper/vpvnp_frontier_extensions.pdf paper/vpvnp_frontier_extensions.zenodo.json paper/vpvnp_frontier_extensions.CITATION.cff paper/vpvnp_frontier_extensions.publication.json \
    src/omsci_hec_n7_nine_new_facet_orbits.om src/omsci_hec7_ridge_hunter.om src/omsci_hec_n7_nine_new_facet_orbits_publish.om \
    proofs/HecN7NineFacets/HECArbitraryGraph.lean proofs/HecN7NineFacets/HEC7WitnessGraphs.lean \
    proofs/HecN7NineFacets/NewHEC7Facet_1.lean proofs/HecN7NineFacets/NewHEC7Facet_2.lean proofs/HecN7NineFacets/NewHEC7Facet_3.lean \
    proofs/HecN7NineFacets/NewHEC7Facet_4.lean proofs/HecN7NineFacets/NewHEC7Facet_5.lean proofs/HecN7NineFacets/NewHEC7Facet_6.lean \
    proofs/HecN7NineFacets/NewHEC7Facet_7.lean proofs/HecN7NineFacets/NewHEC7Facet_8.lean proofs/HecN7NineFacets/NewHEC7Facet_9.lean \
    proofs/HecN7NineFacets/cand7_0xbe753a92be5c68b8_map.bin proofs/HecN7NineFacets/cand7_0x3d6a1e7e93544f8d_map.bin proofs/HecN7NineFacets/cand7_0xee9e07cd142e0f02_map.bin \
    proofs/HecN7NineFacets/cand7_0xf25550c4b3b55890_map.bin proofs/HecN7NineFacets/cand7_0x6f0295df2a97469d_map.bin proofs/HecN7NineFacets/cand7_0x7a06e9a39b857087_map.bin \
    proofs/HecN7NineFacets/cand7_0x5386316545d68a99_map.bin proofs/HecN7NineFacets/cand7_0x254aed1880c986e1_map.bin proofs/HecN7NineFacets/cand7_0x364f833503e34e4d_map.bin \
    proofs/HecN7NineFacets/REPRODUCE.md \
    receipts/exact_algebra_hec_n7_nine_new_facet_orbits_checks.md \
    paper/hec_n7_nine_new_facet_orbits.omp paper/hec_n7_nine_new_facet_orbits.tex paper/hec_n7_nine_new_facet_orbits.pdf paper/hec_n7_nine_new_facet_orbits.zenodo.json paper/hec_n7_nine_new_facet_orbits.CITATION.cff paper/hec_n7_nine_new_facet_orbits.publication.json \
    src/omsci_substrate_intelligence_empirical.om src/omsci_substrate_intelligence_empirical_publish.om \
    proofs/SubstrateIntelligenceEmpirical.lean \
    receipts/wolfram_substrate_intelligence_empirical_collider_checks.md \
    paper/substrate_intelligence_empirical_collider.omp paper/substrate_intelligence_empirical_collider.tex paper/substrate_intelligence_empirical_collider.pdf paper/substrate_intelligence_empirical_collider.zenodo.json paper/substrate_intelligence_empirical_collider.CITATION.cff paper/substrate_intelligence_empirical_collider.publication.json \
    src/omsci_vpvnp_borda_hilbert.om src/omsci_vpvnp_borda_hilbert_sm121_1pflop.om src/omsci_vpvnp_borda_hilbert_publish.om \
    proofs/VpVnpBordaHilbertLaw.lean \
    experiments/vpvnp_borda_hilbert_frontier/FrontierChallenge.lean experiments/vpvnp_borda_hilbert_frontier/FrontierSolution.lean experiments/vpvnp_borda_hilbert_frontier/comparator.json \
    experiments/vpvnp_borda_hilbert_frontier/spark_ext2_nanoda_comparator.txt experiments/vpvnp_borda_hilbert_frontier/spark_1pflop_receipt.txt experiments/vpvnp_borda_hilbert_frontier/spark_om2_and_lean_parity.txt \
    receipts/vpvnp_borda_hilbert_frontier_receipt.md receipts/wolfram_vpvnp_borda_hilbert_frontier.md \
    paper/vpvnp_borda_hilbert_frontier.omp paper/vpvnp_borda_hilbert_frontier.tex paper/vpvnp_borda_hilbert_frontier.pdf paper/vpvnp_borda_hilbert_frontier.zenodo.json paper/vpvnp_borda_hilbert_frontier.CITATION.cff paper/vpvnp_borda_hilbert_frontier.publication.json \
    src/omsci_andw_nine_cwc_world_records.om src/omsci_andw_nine_cwc_world_records_publish.om \
    src/omsci_andw_phi_sa_OUR_K1.om src/omsci_andw_phi_sa_OUR_K4.om src/omsci_andw_phi_sa_OUR_K5.om src/omsci_andw_phi_sa_OUR_K7.om src/omsci_andw_phi_sa_OUR_M1.om src/omsci_andw_phi_sa_OUR_S3.om src/omsci_andw_phi_sa_OUR_S4.om \
    proofs/AndwNineCwcRecords/AndwWorldRecords.lean proofs/AndwNineCwcRecords/REPRODUCE.md \
    receipts/exact_algebra_andw_nine_cwc_world_records_checks.md \
    paper/andw_nine_cwc_world_records.omp paper/andw_nine_cwc_world_records.tex paper/andw_nine_cwc_world_records.pdf paper/andw_nine_cwc_world_records.zenodo.json paper/andw_nine_cwc_world_records.CITATION.cff paper/andw_nine_cwc_world_records.publication.json \
    src/omsci_ips_boolean_bridge.om src/omsci_ips_boolean_bridge_sm121_1pflop.om src/omsci_ips_boolean_bridge_publish.om \
    proofs/IpsBooleanBridgeLaw.lean \
    receipts/ips_boolean_bridge_receipt.md receipts/wolfram_ips_boolean_bridge.md \
    paper/ips_boolean_bridge.omp paper/ips_boolean_bridge.tex paper/ips_boolean_bridge.pdf paper/ips_boolean_bridge.zenodo.json paper/ips_boolean_bridge.cff paper/ips_boolean_bridge.publication.json \
    src/omsci_neural_timeless_decoder.om src/omsci_neural_timeless_decoder_20core.om src/omsci_neural_timeless_decoder_publish.om \
    proofs/NeuralTimelessDecoderLaw.lean receipts/neural_timeless_om2_code_decoder_receipt.md receipts/neural_timeless_real_omc_eval.txt receipts/neural_timeless_decoder_20core.txt \
    paper/neural_timeless_om2_code_decoder.omp paper/neural_timeless_om2_code_decoder.tex paper/neural_timeless_om2_code_decoder.pdf paper/neural_timeless_om2_code_decoder.zenodo.json paper/neural_timeless_om2_code_decoder.CITATION.cff paper/neural_timeless_om2_code_decoder.publication.json \
    src/omsci_valiant_rigidity.om src/omsci_valiant_rigidity_sm121_1pflop.om src/omsci_valiant_rigidity_publish.om \
    proofs/ValiantRigidityBarriersLaw.lean receipts/valiant_rigidity_barriers_receipt.md receipts/wolfram_valiant_rigidity_barriers.md \
    paper/valiant_rigidity_barriers.omp paper/valiant_rigidity_barriers.tex paper/valiant_rigidity_barriers.pdf paper/valiant_rigidity_barriers.zenodo.json paper/valiant_rigidity_barriers.cff paper/valiant_rigidity_barriers.publication.json \
    src/omsci_cat0_mat_contraction.om src/omsci_cat0_mat_contraction_sm121_1pflop.om src/omsci_cat0_mat_contraction_publish.om \
    proofs/VpVnpCat0ContractionLaw.lean receipts/cat0_metric_frontier_receipt.md receipts/wolfram_cat0_mat_contraction.md \
    paper/cat0_metric_frontier.omp paper/cat0_metric_frontier.tex paper/cat0_metric_frontier.pdf paper/cat0_metric_frontier.zenodo.json paper/cat0_metric_frontier.cff paper/cat0_metric_frontier.publication.json \
    src/omsci_riemann_jensen_dbn.om src/omsci_riemann_jensen_dbn_sm121_1pflop.om src/omsci_riemann_jensen_dbn_publish.om \
    proofs/RiemannJensenLiLaw.lean receipts/riemann_jensen_debruijn_newman_collider_receipt.md receipts/wolfram_riemann_jensen_debruijn_newman_checks.md \
    paper/riemann_jensen_debruijn_newman_collider.omp paper/riemann_jensen_debruijn_newman_collider.tex paper/riemann_jensen_debruijn_newman_collider.pdf paper/riemann_jensen_debruijn_newman_collider.zenodo.json paper/riemann_jensen_debruijn_newman_collider.cff paper/riemann_jensen_debruijn_newman_collider.publication.json \
    src/omsci_smolensky_williams.om src/omsci_smolensky_williams_sm121_1pflop.om src/omsci_smolensky_williams_publish.om \
    proofs/SmolenskyWilliamsBridgeLaw.lean receipts/smolensky_williams_ac0p_receipt.md receipts/wolfram_smolensky_williams.md \
    paper/smolensky_williams_ac0p.omp paper/smolensky_williams_ac0p.tex paper/smolensky_williams_ac0p.pdf paper/smolensky_williams_ac0p.zenodo.json paper/smolensky_williams_ac0p.cff paper/smolensky_williams_ac0p.publication.json \
    src/omsci_yang_mills_canyon.om src/omsci_yang_mills_canyon_sm121_1pflop.om src/omsci_yang_mills_canyon_publish.om \
    proofs/YangMillsCrossoverCanyonLaw.lean receipts/yang_mills_crossover_canyon_receipt.md receipts/exact_algebra_yang_mills_crossover_canyon_checks.md \
    paper/yang_mills_crossover_canyon_collider.omp paper/yang_mills_crossover_canyon_collider.tex paper/yang_mills_crossover_canyon_collider.pdf paper/yang_mills_crossover_canyon_collider.zenodo.json paper/yang_mills_crossover_canyon_collider.cff paper/yang_mills_crossover_canyon_collider.publication.json \
    src/omsci_hec_n8_five_new_facet_orbits.om src/omsci_hec8_ridge_hunter.om src/omsci_hec_n8_five_new_facet_orbits_publish.om \
    proofs/HecN8FiveFacets/HECArbitraryGraph.lean proofs/HecN8FiveFacets/HEC8WitnessGraphs.lean proofs/HecN8FiveFacets/REPRODUCE.md \
    receipts/hec_n8_five_new_facet_orbits_receipt.md receipts/exact_algebra_hec_n8_five_new_facet_orbits_checks.md \
    paper/hec_n8_five_new_facet_orbits.omp paper/hec_n8_five_new_facet_orbits.tex paper/hec_n8_five_new_facet_orbits.pdf paper/hec_n8_five_new_facet_orbits.zenodo.json paper/hec_n8_five_new_facet_orbits.CITATION.cff paper/hec_n8_five_new_facet_orbits.publication.json \
    src/omsci_flag_k7_matrix_lifting.om src/omsci_flag8_mat_cert.om src/omsci_flag_k7_matrix_lifting_publish.om \
    proofs/FlagAlgebraMatLift/FlagAlgebraMatLift.lean proofs/FlagAlgebraMatLift/FlagAlgebraMatNegCtrl.lean proofs/FlagAlgebraMatLift/REPRODUCE.md \
    receipts/flag_k7_matrix_lifting_receipt.md receipts/exact_algebra_flag_k7_matrix_lifting_checks.md \
    paper/flag_k7_matrix_lifting.omp paper/flag_k7_matrix_lifting.tex paper/flag_k7_matrix_lifting.pdf paper/flag_k7_matrix_lifting.zenodo.json paper/flag_k7_matrix_lifting.CITATION.cff paper/flag_k7_matrix_lifting.publication.json \
    src/omsci_navier_stokes_dyadic_bkm.om src/omsci_navier_stokes_dyadic_bkm_sm121_1pflop.om src/omsci_navier_stokes_dyadic_bkm_publish.om \
    proofs/NavierStokesDyadicBkmLaw.lean receipts/navier_stokes_dyadic_bkm_collider_receipt.md receipts/exact_algebra_navier_stokes_dyadic_bkm_checks.md \
    paper/navier_stokes_dyadic_bkm_collider.omp paper/navier_stokes_dyadic_bkm_collider.tex paper/navier_stokes_dyadic_bkm_collider.pdf paper/navier_stokes_dyadic_bkm_collider.zenodo.json paper/navier_stokes_dyadic_bkm_collider.cff paper/navier_stokes_dyadic_bkm_collider.publication.json \
    src/omsci_yang_mills_su3.om src/omsci_yang_mills_su3_sm121_1pflop.om src/omsci_yang_mills_su3_publish.om \
    proofs/YangMillsSu3MassGapLaw.lean receipts/yang_mills_su3_mass_gap_receipt.md receipts/exact_algebra_yang_mills_su3_mass_gap_checks.md \
    paper/yang_mills_su3_mass_gap_collider.omp paper/yang_mills_su3_mass_gap_collider.tex paper/yang_mills_su3_mass_gap_collider.pdf paper/yang_mills_su3_mass_gap_collider.zenodo.json paper/yang_mills_su3_mass_gap_collider.cff paper/yang_mills_su3_mass_gap_collider.publication.json \
    src/omsci_gct_kronecker_spd.om src/omsci_gct_kronecker_spd_sm121_1pflop.om src/omsci_gct_kronecker_spd_publish.om \
    proofs/GctKroneckerSpdLaw.lean receipts/gct_kronecker_spd_collider_receipt.md receipts/exact_algebra_gct_kronecker_spd_collider_checks.md \
    paper/gct_kronecker_spd_collider.omp paper/gct_kronecker_spd_collider.tex paper/gct_kronecker_spd_collider.pdf paper/gct_kronecker_spd_collider.zenodo.json paper/gct_kronecker_spd_collider.cff paper/gct_kronecker_spd_collider.publication.json \
    src/omsci_bsd_higher_rank.om src/omsci_bsd_higher_rank_sm121_1pflop.om src/omsci_bsd_higher_rank_publish.om \
    proofs/BsdHigherRankLaw.lean receipts/bsd_higher_rank_regulator_collider_receipt.md receipts/exact_algebra_bsd_higher_rank_checks.md \
    paper/bsd_higher_rank_regulator_collider.omp paper/bsd_higher_rank_regulator_collider.tex paper/bsd_higher_rank_regulator_collider.pdf paper/bsd_higher_rank_regulator_collider.zenodo.json paper/bsd_higher_rank_regulator_collider.cff paper/bsd_higher_rank_regulator_collider.publication.json \
    src/omsci_yang_mills_rg_transfer.om src/omsci_yang_mills_rg_transfer_sm121_1pflop.om src/omsci_yang_mills_rg_transfer_publish.om \
    proofs/YangMillsMultiScaleRgTransferLaw.lean receipts/yang_mills_multi_scale_rg_transfer_receipt.md receipts/exact_algebra_yang_mills_multi_scale_rg_transfer_checks.md \
    paper/yang_mills_multi_scale_rg_transfer_collider.omp paper/yang_mills_multi_scale_rg_transfer_collider.tex paper/yang_mills_multi_scale_rg_transfer_collider.pdf paper/yang_mills_multi_scale_rg_transfer_collider.zenodo.json paper/yang_mills_multi_scale_rg_transfer_collider.cff paper/yang_mills_multi_scale_rg_transfer_collider.publication.json \
    src/omsci_monotone_kw_razborov_tardos.om src/omsci_monotone_kw_razborov_tardos_sm121_1pflop.om src/omsci_monotone_kw_razborov_tardos_publish.om \
    proofs/MonotoneKwRazborovTardosLaw.lean receipts/monotone_kw_razborov_tardos_collider_receipt.md receipts/exact_algebra_monotone_kw_razborov_tardos_collider_checks.md \
    paper/monotone_kw_razborov_tardos_collider.omp paper/monotone_kw_razborov_tardos_collider.tex paper/monotone_kw_razborov_tardos_collider.pdf paper/monotone_kw_razborov_tardos_collider.zenodo.json paper/monotone_kw_razborov_tardos_collider.cff paper/monotone_kw_razborov_tardos_collider.publication.json \
    src/omsci_autocorr_sidon_sdp.om src/omsci_autocorr_sidon_sdp_publish.om \
    proofs/AutocorrSidonSdpLaw.lean receipts/autocorr_sidon_sector_sdp_receipt.md receipts/exact_algebra_autocorr_sidon_sector_sdp_checks.md \
    paper/autocorr_sidon_sector_sdp.omp paper/autocorr_sidon_sector_sdp.tex paper/autocorr_sidon_sector_sdp.pdf paper/autocorr_sidon_sector_sdp.zenodo.json paper/autocorr_sidon_sector_sdp.CITATION.cff paper/autocorr_sidon_sector_sdp.publication.json \
    src/omsci_hodge_algebraic_cycles.om src/omsci_hodge_algebraic_cycles_sm121_1pflop.om src/omsci_hodge_algebraic_cycles_publish.om \
    proofs/HodgeAlgebraicCyclesLaw.lean receipts/hodge_algebraic_cycles_collider_receipt.md receipts/exact_algebra_hodge_algebraic_cycles_checks.md \
    paper/hodge_algebraic_cycles_collider.omp paper/hodge_algebraic_cycles_collider.tex paper/hodge_algebraic_cycles_collider.pdf paper/hodge_algebraic_cycles_collider.zenodo.json paper/hodge_algebraic_cycles_collider.cff paper/hodge_algebraic_cycles_collider.publication.json \
    src/omsci_yang_mills_uv_af.om src/omsci_yang_mills_uv_af_sm121_1pflop.om src/omsci_yang_mills_uv_af_publish.om \
    proofs/YangMillsUvAsymptoticFreedomLaw.lean receipts/yang_mills_uv_asymptotic_freedom_receipt.md receipts/exact_algebra_yang_mills_uv_asymptotic_freedom_checks.md \
    paper/yang_mills_uv_asymptotic_freedom_collider.omp paper/yang_mills_uv_asymptotic_freedom_collider.tex paper/yang_mills_uv_asymptotic_freedom_collider.pdf paper/yang_mills_uv_asymptotic_freedom_collider.zenodo.json paper/yang_mills_uv_asymptotic_freedom_collider.cff paper/yang_mills_uv_asymptotic_freedom_collider.publication.json \
    src/omsci_pvsnp_algebrization_mcsp.om src/omsci_pvsnp_algebrization_mcsp_sm121_1pflop.om src/omsci_pvsnp_algebrization_mcsp_publish.om \
    proofs/AlgebrizationMcspBarriersLaw.lean receipts/pvsnp_algebrization_mcsp_barriers_collider_receipt.md receipts/exact_algebra_pvsnp_algebrization_mcsp_barriers_collider_checks.md \
    paper/pvsnp_algebrization_mcsp_barriers_collider.omp paper/pvsnp_algebrization_mcsp_barriers_collider.tex paper/pvsnp_algebrization_mcsp_barriers_collider.pdf paper/pvsnp_algebrization_mcsp_barriers_collider.zenodo.json paper/pvsnp_algebrization_mcsp_barriers_collider.cff paper/pvsnp_algebrization_mcsp_barriers_collider.publication.json \
    src/omsci_abc_szpiro_ramanujan.om src/omsci_abc_szpiro_ramanujan_sm121_1pflop.om src/omsci_abc_szpiro_ramanujan_publish.om \
    proofs/AbcSzpiroRamanujanLaw.lean receipts/abc_szpiro_ramanujan_satotate_collider_receipt.md receipts/exact_algebra_abc_szpiro_ramanujan_checks.md \
    paper/abc_szpiro_ramanujan_satotate_collider.omp paper/abc_szpiro_ramanujan_satotate_collider.tex paper/abc_szpiro_ramanujan_satotate_collider.pdf paper/abc_szpiro_ramanujan_satotate_collider.zenodo.json paper/abc_szpiro_ramanujan_satotate_collider.cff paper/abc_szpiro_ramanujan_satotate_collider.publication.json \
    src/omsci_pvsnp_proof_complexity_tfnp.om src/omsci_pvsnp_proof_complexity_tfnp_sm121_1pflop.om src/omsci_pvsnp_proof_complexity_tfnp_publish.om \
    proofs/ProofComplexityTfnpLaw.lean receipts/pvsnp_proof_complexity_tfnp_collider_receipt.md receipts/exact_algebra_pvsnp_proof_complexity_tfnp_collider_checks.md \
    paper/pvsnp_proof_complexity_tfnp_collider.omp paper/pvsnp_proof_complexity_tfnp_collider.tex paper/pvsnp_proof_complexity_tfnp_collider.pdf paper/pvsnp_proof_complexity_tfnp_collider.zenodo.json paper/pvsnp_proof_complexity_tfnp_collider.cff paper/pvsnp_proof_complexity_tfnp_collider.publication.json \
    src/omsci_collatz_syracuse_steiner.om src/omsci_collatz_syracuse_steiner_sm121_1pflop.om src/omsci_collatz_syracuse_steiner_publish.om \
    proofs/CollatzSyracuseSteinerLaw.lean receipts/collatz_syracuse_steiner_cycle_receipt.md receipts/exact_algebra_collatz_syracuse_steiner_cycle_checks.md \
    paper/collatz_syracuse_steiner_cycle_collider.omp paper/collatz_syracuse_steiner_cycle_collider.tex paper/collatz_syracuse_steiner_cycle_collider.pdf paper/collatz_syracuse_steiner_cycle_collider.zenodo.json paper/collatz_syracuse_steiner_cycle_collider.CITATION.cff paper/collatz_syracuse_steiner_cycle_collider.publication.json \
    src/omsci_yang_mills_bpst.om src/omsci_yang_mills_bpst_sm121_1pflop.om src/omsci_yang_mills_bpst_publish.om \
    proofs/YangMillsBpstInstantonLaw.lean receipts/yang_mills_bpst_instanton_bogomolny_receipt.md receipts/exact_algebra_yang_mills_bpst_instanton_bogomolny_checks.md \
    paper/yang_mills_bpst_instanton_bogomolny_collider.omp paper/yang_mills_bpst_instanton_bogomolny_collider.tex paper/yang_mills_bpst_instanton_bogomolny_collider.pdf paper/yang_mills_bpst_instanton_bogomolny_collider.zenodo.json paper/yang_mills_bpst_instanton_bogomolny_collider.cff paper/yang_mills_bpst_instanton_bogomolny_collider.publication.json \
    src/omsci_matmul_tensor_rank_lb.om src/omsci_matmul_flip_collider.om src/omsci_matmul_tensor_rank_lb_publish.om \
    proofs/MatmulTensorRankBreakthroughLaw.lean receipts/matmul_tensor_rank_and_lower_bound_breakthrough_receipt.md receipts/exact_algebra_matmul_tensor_rank_and_lower_bound_breakthrough_checks.md \
    paper/matmul_tensor_rank_and_lower_bound_breakthrough.omp paper/matmul_tensor_rank_and_lower_bound_breakthrough.tex paper/matmul_tensor_rank_and_lower_bound_breakthrough.pdf paper/matmul_tensor_rank_and_lower_bound_breakthrough.zenodo.json paper/matmul_tensor_rank_and_lower_bound_breakthrough.cff paper/matmul_tensor_rank_and_lower_bound_breakthrough.publication.json \
    src/omsci_yang_mills_closed_surface.om src/omsci_yang_mills_closed_surface_publish.om \
    proofs/YangMillsClosedSurfaceCanyonLaw.lean receipts/yang_mills_4d_closed_surface_canyon_receipt.md receipts/exact_algebra_yang_mills_closed_surface_checks.md \
    paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp paper/yang_mills_4d_closed_surface_canyon_breakthrough.tex paper/yang_mills_4d_closed_surface_canyon_breakthrough.pdf paper/yang_mills_4d_closed_surface_canyon_breakthrough.zenodo.json paper/yang_mills_4d_closed_surface_canyon_breakthrough.cff paper/yang_mills_4d_closed_surface_canyon_breakthrough.publication.json \
    src/omsci_riemann_jensen_d456.om src/omsci_riemann_jensen_d456_sweep.om src/omsci_riemann_jensen_d456_publish.om \
    proofs/RiemannJensenHighDegreeLaw.lean receipts/riemann_jensen_d4_d5_d6_high_shift_cert_receipt.md receipts/exact_algebra_riemann_jensen_d4_d5_d6_checks.md \
    paper/riemann_jensen_d4_d5_d6_high_shift_cert.omp paper/riemann_jensen_d4_d5_d6_high_shift_cert.tex paper/riemann_jensen_d4_d5_d6_high_shift_cert.pdf paper/riemann_jensen_d4_d5_d6_high_shift_cert.zenodo.json paper/riemann_jensen_d4_d5_d6_high_shift_cert.cff paper/riemann_jensen_d4_d5_d6_high_shift_cert.publication.json \
    src/omsci_yang_mills_su3_closed_surface.om src/omsci_yang_mills_su3_closed_surface_publish.om \
    proofs/YangMillsSu3ClosedSurfaceLaw.lean receipts/yang_mills_4d_su3_closed_surface_canyon_receipt.md receipts/exact_algebra_yang_mills_su3_closed_surface_checks.md \
    paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.tex paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.pdf paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.zenodo.json paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.cff paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.publication.json \
    src/omsci_ns_high_shell.om src/omsci_ns_high_shell_sweep.om src/omsci_ns_high_shell_publish.om \
    proofs/NavierStokesHighShellBlowupLaw.lean receipts/navier_stokes_high_shell_blowup_cert_receipt.md receipts/exact_algebra_navier_stokes_high_shell_checks.md \
    paper/navier_stokes_high_shell_blowup_cert.omp paper/navier_stokes_high_shell_blowup_cert.tex paper/navier_stokes_high_shell_blowup_cert.pdf paper/navier_stokes_high_shell_blowup_cert.zenodo.json paper/navier_stokes_high_shell_blowup_cert.cff paper/navier_stokes_high_shell_blowup_cert.publication.json \
    src/omsci_bmc_exact_cert.om src/omsci_bmc_frontier_collider.om src/omsci_bmc_exact_cert_publish.om \
    proofs/BooleanMultiplicativeComplexityLaw.lean receipts/boolean_multiplicative_complexity_exact_cert_receipt.md receipts/exact_algebra_boolean_multiplicative_complexity_exact_cert_checks.md \
    paper/boolean_multiplicative_complexity_exact_cert.omp paper/boolean_multiplicative_complexity_exact_cert.tex paper/boolean_multiplicative_complexity_exact_cert.pdf paper/boolean_multiplicative_complexity_exact_cert.zenodo.json paper/boolean_multiplicative_complexity_exact_cert.cff paper/boolean_multiplicative_complexity_exact_cert.publication.json \
    src/omsci_omega_singularity_fabric.om src/omsci_omega_singularity_fabric_publish.om \
    proofs/OmegaMillionSingularityLaw.lean receipts/omega_inspector_omega_singularity_fabric_checks.md receipts/lean4_omega_singularity_fabric_verify.txt \
    paper/omega_singularity_fabric.omp paper/omega_singularity_fabric.tex paper/omega_singularity_fabric.pdf paper/omega_singularity_fabric.zenodo.json paper/omega_singularity_fabric.cff paper/omega_singularity_fabric.publication.json \
    src/omsci_trillion_droid_om2_fabric.om src/omsci_trillion_droid_om2_fabric_publish.om \
    proofs/OmegaTrillionDroidFabricLaw.lean proofs/OmegaPlanetaryDroidCellLaw.lean receipts/omega_inspector_trillion_droid_om2_fabric_checks.md receipts/lean4_trillion_droid_om2_fabric_verify.txt \
    paper/trillion_droid_om2_fabric.omp paper/trillion_droid_om2_fabric.tex paper/trillion_droid_om2_fabric.pdf paper/trillion_droid_om2_fabric.zenodo.json paper/trillion_droid_om2_fabric.cff paper/trillion_droid_om2_fabric.publication.json \
    src/omsci_hec_n8_deep_frontier.om src/omsci_hec_n8_deep_frontier_publish.om \
    proofs/HecN8DeepFrontier/NewHEC8DeepFacet_2.lean proofs/HecN8DeepFrontier/NewHEC8DeepFacet_3.lean proofs/HecN8DeepFrontier/NewHEC8DeepFacet_4.lean proofs/HecN8DeepFrontier/NewHEC8DeepFacet_5.lean proofs/HecN8DeepFrontier/NewHEC8DeepFacet_6.lean proofs/HecN8DeepFrontier/NewHEC8DeepFacet_7.lean proofs/HecN8DeepFrontier/NewHEC8DeepFacet_8.lean \
    receipts/hec_n8_deep_frontier_receipt.md receipts/exact_algebra_hec_n8_deep_frontier_checks.md \
    paper/hec_n8_deep_frontier_and_n9_first_orbit.omp paper/hec_n8_deep_frontier_and_n9_first_orbit.tex paper/hec_n8_deep_frontier_and_n9_first_orbit.pdf paper/hec_n8_deep_frontier_and_n9_first_orbit.zenodo.json paper/hec_n8_deep_frontier_and_n9_first_orbit.CITATION.cff paper/hec_n8_deep_frontier_and_n9_first_orbit.publication.json \
    src/omsci_hec_n9_first_orbits.om src/omsci_hec_n9_first_orbits_publish.om src/omsci_hec9_ridge_hunter.om src/omsci_hec9_ridge_walker.om src/omsci_hec9_contraction_prover.om src/omsci_hec9_orbit_sep.om \
    proofs/HecN9FirstOrbits/HEC9WitnessGraphs.lean proofs/HecN9FirstOrbits/NewHEC9Facet_1.lean proofs/HecN9FirstOrbits/NewHEC9Facet_2.lean proofs/HecN9FirstOrbits/NewHEC9Facet_3.lean proofs/HecN9FirstOrbits/NewHEC9Facet_4.lean \
    receipts/hec_n9_first_orbits_receipt.md receipts/omega_inspector_hec_n9_first_orbits_checks.md receipts/exact_algebra_hec_n9_first_orbits_checks.md \
    paper/hec_n9_first_orbits.omp paper/hec_n9_first_orbits.tex paper/hec_n9_first_orbits.pdf paper/hec_n9_first_orbits.zenodo.json paper/hec_n9_first_orbits.cff paper/hec_n9_first_orbits.publication.json \
    src/omsci_fmm_zt_additions_collider.om src/omsci_fmm_zt_additions_collider_publish.om \
    proofs/FmmWorldRecords.lean receipts/omega_inspector_fmm_zt_additions_collider_checks.md \
    paper/fmm_zt_additions_collider.omp paper/fmm_zt_additions_collider.tex paper/fmm_zt_additions_collider.pdf paper/fmm_zt_additions_collider.zenodo.json paper/fmm_zt_additions_collider.cff paper/fmm_zt_additions_collider.publication.json \
    src/omsci_brouwer_cwc_d12_world_records.om src/omsci_brouwer_cwc_d12_world_records_publish.om \
    proofs/BrouwerCwcWorldRecords.lean receipts/omega_inspector_brouwer_cwc_d12_world_records_checks.md \
    paper/brouwer_cwc_d12_world_records.omp paper/brouwer_cwc_d12_world_records.tex paper/brouwer_cwc_d12_world_records.pdf paper/brouwer_cwc_d12_world_records.zenodo.json paper/brouwer_cwc_d12_world_records.cff paper/brouwer_cwc_d12_world_records.publication.json \
    src/omsci_signed_difference_sets_29_world_records.om src/omsci_signed_difference_sets_29_world_records_publish.om \
    proofs/CombWorldRecords.lean proofs/CombWorldRecordsW2.lean receipts/omega_inspector_signed_difference_sets_29_world_records_checks.md \
    paper/signed_difference_sets_29_world_records.omp paper/signed_difference_sets_29_world_records.tex paper/signed_difference_sets_29_world_records.pdf paper/signed_difference_sets_29_world_records.zenodo.json paper/signed_difference_sets_29_world_records.cff paper/signed_difference_sets_29_world_records.publication.json \
    src/omsci_fmm_zt_additions_wave2_collider.om src/omsci_fmm_zt_additions_wave2_collider_publish.om \
    proofs/FmmWorldRecordsWave2.lean receipts/omega_inspector_fmm_zt_additions_wave2_collider_checks.md \
    paper/fmm_zt_additions_wave2_collider.omp paper/fmm_zt_additions_wave2_collider.tex paper/fmm_zt_additions_wave2_collider.pdf paper/fmm_zt_additions_wave2_collider.zenodo.json paper/fmm_zt_additions_wave2_collider.cff paper/fmm_zt_additions_wave2_collider.publication.json \
    src/omsci_omzk01_goldilocks_fp2_stark.om src/omsci_omzk01_goldilocks_fp2_stark_publish.om \
    proofs/OmzkStarkLaw.lean receipts/omega_inspector_omzk01_goldilocks_fp2_stark_checks.md \
    paper/omzk01_goldilocks_fp2_stark.omp paper/omzk01_goldilocks_fp2_stark.tex paper/omzk01_goldilocks_fp2_stark.pdf paper/omzk01_goldilocks_fp2_stark.zenodo.json paper/omzk01_goldilocks_fp2_stark.cff paper/omzk01_goldilocks_fp2_stark.publication.json \
    src/omsci_labs_17_world_records_n228_268.om src/omsci_labs_17_world_records_n228_268_publish.om \
    proofs/LabsWorldRecordsW2.lean receipts/omega_inspector_labs_17_world_records_n228_268_checks.md \
    paper/labs_17_world_records_n228_268.omp paper/labs_17_world_records_n228_268.tex paper/labs_17_world_records_n228_268.pdf paper/labs_17_world_records_n228_268.zenodo.json paper/labs_17_world_records_n228_268.cff paper/labs_17_world_records_n228_268.publication.json \
    src/omsci_labs_16_world_records_n270_300.om src/omsci_labs_16_world_records_n270_300_publish.om \
    proofs/LabsWorldRecordsW1.lean receipts/omega_inspector_labs_16_world_records_n270_300_checks.md \
    paper/labs_16_world_records_n270_300.omp paper/labs_16_world_records_n270_300.tex paper/labs_16_world_records_n270_300.pdf paper/labs_16_world_records_n270_300.zenodo.json paper/labs_16_world_records_n270_300.cff paper/labs_16_world_records_n270_300.publication.json \
    src/omsci_omfhe01_rlwe_bfv_n4096_depth2.om src/omsci_omfhe01_rlwe_bfv_n4096_depth2_publish.om \
    proofs/OmfheRlweLaw.lean receipts/omega_inspector_omfhe01_rlwe_bfv_n4096_depth2_checks.md \
    paper/omfhe01_rlwe_bfv_n4096_depth2.omp paper/omfhe01_rlwe_bfv_n4096_depth2.tex paper/omfhe01_rlwe_bfv_n4096_depth2.pdf paper/omfhe01_rlwe_bfv_n4096_depth2.zenodo.json paper/omfhe01_rlwe_bfv_n4096_depth2.cff paper/omfhe01_rlwe_bfv_n4096_depth2.publication.json \
    src/omsci_butson_hadamard_bh46_bh74_6.om src/omsci_butson_hadamard_bh46_bh74_6_publish.om \
    proofs/QuantumWorldRecordsW1.lean receipts/omega_inspector_butson_hadamard_bh46_bh74_6_checks.md \
    paper/butson_hadamard_bh46_bh74_6.omp paper/butson_hadamard_bh46_bh74_6.tex paper/butson_hadamard_bh46_bh74_6.pdf paper/butson_hadamard_bh46_bh74_6.zenodo.json paper/butson_hadamard_bh46_bh74_6.cff paper/butson_hadamard_bh46_bh74_6.publication.json \
    src/omsci_labs_14_world_records_n318_391.om src/omsci_labs_14_world_records_n318_391_publish.om \
    proofs/LabsWorldRecordsW3.lean receipts/omega_inspector_labs_14_world_records_n318_391_checks.md \
    paper/labs_14_world_records_n318_391.omp paper/labs_14_world_records_n318_391.tex paper/labs_14_world_records_n318_391.pdf paper/labs_14_world_records_n318_391.zenodo.json paper/labs_14_world_records_n318_391.cff paper/labs_14_world_records_n318_391.publication.json \
    src/omsci_omfhe02_rlwe_bfv_n8192_depth4.om src/omsci_omfhe02_rlwe_bfv_n8192_depth4_publish.om \
    proofs/OmfheN8192Law.lean receipts/omega_inspector_omfhe02_rlwe_bfv_n8192_depth4_checks.md \
    paper/omfhe02_rlwe_bfv_n8192_depth4.omp paper/omfhe02_rlwe_bfv_n8192_depth4.tex paper/omfhe02_rlwe_bfv_n8192_depth4.pdf paper/omfhe02_rlwe_bfv_n8192_depth4.zenodo.json paper/omfhe02_rlwe_bfv_n8192_depth4.cff paper/omfhe02_rlwe_bfv_n8192_depth4.publication.json \
    src/omsci_labs_10_world_records_n204_537.om src/omsci_labs_10_world_records_n204_537_publish.om \
    proofs/LabsWorldRecordsW4.lean receipts/omega_inspector_labs_10_world_records_n204_537_checks.md \
    paper/labs_10_world_records_n204_537.omp paper/labs_10_world_records_n204_537.tex paper/labs_10_world_records_n204_537.pdf paper/labs_10_world_records_n204_537.zenodo.json paper/labs_10_world_records_n204_537.cff paper/labs_10_world_records_n204_537.publication.json \
    src/omsci_omzk03_labs234_fp2_stark.om src/omsci_omzk03_labs234_fp2_stark_publish.om \
    proofs/OmzkLabs234StarkLaw.lean receipts/omega_inspector_omzk03_labs234_fp2_stark_checks.md \
    paper/omzk03_labs234_fp2_stark.omp paper/omzk03_labs234_fp2_stark.tex paper/omzk03_labs234_fp2_stark.pdf paper/omzk03_labs234_fp2_stark.zenodo.json paper/omzk03_labs234_fp2_stark.cff paper/omzk03_labs234_fp2_stark.publication.json \
    src/omsci_butson_hadamard_bh122_6.om src/omsci_butson_hadamard_bh122_6_publish.om \
    proofs/QuantumWorldRecordsW2.lean receipts/omega_inspector_butson_hadamard_bh122_6_checks.md \
    paper/butson_hadamard_bh122_6.omp paper/butson_hadamard_bh122_6.tex paper/butson_hadamard_bh122_6.pdf paper/butson_hadamard_bh122_6.zenodo.json paper/butson_hadamard_bh122_6.cff paper/butson_hadamard_bh122_6.publication.json \
    src/omsci_labs_8_world_records_n235_442.om src/omsci_labs_8_world_records_n235_442_publish.om \
    proofs/LabsWorldRecordsW5.lean receipts/omega_inspector_labs_8_world_records_n235_442_checks.md \
    paper/labs_8_world_records_n235_442.omp paper/labs_8_world_records_n235_442.tex paper/labs_8_world_records_n235_442.pdf paper/labs_8_world_records_n235_442.zenodo.json paper/labs_8_world_records_n235_442.cff paper/labs_8_world_records_n235_442.publication.json \
    src/omsci_omzk04_bh46_fp2_stark.om src/omsci_omzk04_bh46_fp2_stark_publish.om \
    proofs/OmzkBh46StarkLaw.lean receipts/omega_inspector_omzk04_bh46_fp2_stark_checks.md \
    paper/omzk04_bh46_fp2_stark.omp paper/omzk04_bh46_fp2_stark.tex paper/omzk04_bh46_fp2_stark.pdf paper/omzk04_bh46_fp2_stark.zenodo.json paper/omzk04_bh46_fp2_stark.cff paper/omzk04_bh46_fp2_stark.publication.json \
    src/omsci_omfhe03_labs235_depth2_bfv.om src/omsci_omfhe03_labs235_depth2_bfv_publish.om \
    proofs/OmfheLabs235Law.lean receipts/omega_inspector_omfhe03_labs235_depth2_bfv_checks.md \
    paper/omfhe03_labs235_depth2_bfv.omp paper/omfhe03_labs235_depth2_bfv.tex paper/omfhe03_labs235_depth2_bfv.pdf paper/omfhe03_labs235_depth2_bfv.zenodo.json paper/omfhe03_labs235_depth2_bfv.cff paper/omfhe03_labs235_depth2_bfv.publication.json \
    src/omsci_can_ca333_t4_k24_v3_world_record.om src/omsci_can_ca333_t4_k24_v3_world_record_publish.om \
    proofs/CanWorldRecordsW1.lean receipts/omega_inspector_can_ca333_t4_k24_v3_world_record_checks.md \
    paper/can_ca333_t4_k24_v3_world_record.omp paper/can_ca333_t4_k24_v3_world_record.tex paper/can_ca333_t4_k24_v3_world_record.pdf paper/can_ca333_t4_k24_v3_world_record.zenodo.json paper/can_ca333_t4_k24_v3_world_record.cff paper/can_ca333_t4_k24_v3_world_record.publication.json \
    src/omsci_labs_7_world_records_n528_586.om src/omsci_labs_7_world_records_n528_586_publish.om \
    proofs/LabsWorldRecordsW6.lean receipts/omega_inspector_labs_7_world_records_n528_586_checks.md \
    paper/labs_7_world_records_n528_586.omp paper/labs_7_world_records_n528_586.tex paper/labs_7_world_records_n528_586.pdf paper/labs_7_world_records_n528_586.zenodo.json paper/labs_7_world_records_n528_586.cff paper/labs_7_world_records_n528_586.publication.json \
    src/omsci_omzk05_bh122_fp2_stark.om src/omsci_omzk05_bh122_fp2_stark_publish.om \
    proofs/OmzkBh122StarkLaw.lean receipts/omega_inspector_omzk05_bh122_fp2_stark_checks.md \
    paper/omzk05_bh122_fp2_stark.omp paper/omzk05_bh122_fp2_stark.tex paper/omzk05_bh122_fp2_stark.pdf paper/omzk05_bh122_fp2_stark.zenodo.json paper/omzk05_bh122_fp2_stark.cff paper/omzk05_bh122_fp2_stark.publication.json \
    src/omsci_omzk06_can333_fp2_stark.om src/omsci_omzk06_can333_fp2_stark_publish.om \
    proofs/OmzkCan333StarkLaw.lean receipts/omega_inspector_omzk06_can333_fp2_stark_checks.md \
    paper/omzk06_can333_fp2_stark.omp paper/omzk06_can333_fp2_stark.tex paper/omzk06_can333_fp2_stark.pdf paper/omzk06_can333_fp2_stark.zenodo.json paper/omzk06_can333_fp2_stark.cff paper/omzk06_can333_fp2_stark.publication.json \
    src/omsci_omfhe04_rlwe_bfv_n16384_depth6.om src/omsci_omfhe04_rlwe_bfv_n16384_depth6_publish.om \
    proofs/OmfheN16384Law.lean receipts/omega_inspector_omfhe04_rlwe_bfv_n16384_depth6_checks.md \
    paper/omfhe04_rlwe_bfv_n16384_depth6.omp paper/omfhe04_rlwe_bfv_n16384_depth6.tex paper/omfhe04_rlwe_bfv_n16384_depth6.pdf paper/omfhe04_rlwe_bfv_n16384_depth6.zenodo.json paper/omfhe04_rlwe_bfv_n16384_depth6.cff paper/omfhe04_rlwe_bfv_n16384_depth6.publication.json \
    src/omsci_butson_hadamard_bh202_6.om src/omsci_butson_hadamard_bh202_6_publish.om \
    proofs/QuantumWorldRecordsW4.lean receipts/omega_inspector_butson_hadamard_bh202_6_checks.md \
    paper/butson_hadamard_bh202_6.omp paper/butson_hadamard_bh202_6.tex paper/butson_hadamard_bh202_6.pdf paper/butson_hadamard_bh202_6.zenodo.json paper/butson_hadamard_bh202_6.cff paper/butson_hadamard_bh202_6.publication.json \
    src/omsci_butson_hadamard_bh110_bh146_6.om src/omsci_butson_hadamard_bh110_bh146_6_publish.om \
    proofs/QuantumWorldRecordsW3.lean receipts/omega_inspector_butson_hadamard_bh110_bh146_6_checks.md \
    paper/butson_hadamard_bh110_bh146_6.omp paper/butson_hadamard_bh110_bh146_6.tex paper/butson_hadamard_bh110_bh146_6.pdf paper/butson_hadamard_bh110_bh146_6.zenodo.json paper/butson_hadamard_bh110_bh146_6.cff paper/butson_hadamard_bh110_bh146_6.publication.json \
    src/omsci_can_ca270_t4_k18_v3_world_record.om src/omsci_can_ca270_t4_k18_v3_world_record_publish.om \
    proofs/CanWorldRecordsW2a.lean receipts/omega_inspector_can_ca270_t4_k18_v3_world_record_checks.md \
    paper/can_ca270_t4_k18_v3_world_record.omp paper/can_ca270_t4_k18_v3_world_record.tex paper/can_ca270_t4_k18_v3_world_record.pdf paper/can_ca270_t4_k18_v3_world_record.zenodo.json paper/can_ca270_t4_k18_v3_world_record.cff paper/can_ca270_t4_k18_v3_world_record.publication.json \
    src/omsci_omzk07_labs586_fp2_stark.om src/omsci_omzk07_labs586_fp2_stark_publish.om \
    proofs/OmzkLabs586StarkLaw.lean receipts/omega_inspector_omzk07_labs586_fp2_stark_checks.md \
    paper/omzk07_labs586_fp2_stark.omp paper/omzk07_labs586_fp2_stark.tex paper/omzk07_labs586_fp2_stark.pdf paper/omzk07_labs586_fp2_stark.zenodo.json paper/omzk07_labs586_fp2_stark.cff paper/omzk07_labs586_fp2_stark.publication.json \
    src/omsci_wormhole_world_network.om src/omsci_wormhole_world_network_publish.om \
    proofs/OmegaWormholeWorldLaw.lean receipts/omega_inspector_wormhole_world_network_checks.md \
    paper/wormhole_world_network.omp paper/wormhole_world_network.tex paper/wormhole_world_network.pdf paper/wormhole_world_network.zenodo.json paper/wormhole_world_network.cff paper/wormhole_world_network.publication.json \
    src/omsci_wormhole_cross_isa_dag.om src/omsci_wormhole_cross_isa_dag_publish.om \
    proofs/OmegaWormholeSkillDagLaw.lean receipts/omega_inspector_wormhole_cross_isa_dag_checks.md \
    paper/wormhole_cross_isa_dag.omp paper/wormhole_cross_isa_dag.tex paper/wormhole_cross_isa_dag.pdf paper/wormhole_cross_isa_dag.zenodo.json paper/wormhole_cross_isa_dag.cff paper/wormhole_cross_isa_dag.publication.json \
    src/omsci_wormhole_zk_fhe_world.om src/omsci_wormhole_zk_fhe_world_publish.om \
    proofs/OmegaWormholeZkFheLaw.lean receipts/omega_inspector_wormhole_zk_fhe_world_checks.md \
    paper/wormhole_zk_fhe_world.omp paper/wormhole_zk_fhe_world.tex paper/wormhole_zk_fhe_world.pdf paper/wormhole_zk_fhe_world.zenodo.json paper/wormhole_zk_fhe_world.cff paper/wormhole_zk_fhe_world.publication.json \
    src/omsci_butson_hadamard_bh190_6.om src/omsci_butson_hadamard_bh190_6_publish.om \
    proofs/QuantumWorldRecordsW6.lean receipts/omega_inspector_butson_hadamard_bh190_6_checks.md \
    paper/butson_hadamard_bh190_6.omp paper/butson_hadamard_bh190_6.tex paper/butson_hadamard_bh190_6.pdf paper/butson_hadamard_bh190_6.zenodo.json paper/butson_hadamard_bh190_6.cff paper/butson_hadamard_bh190_6.publication.json \
    src/omsci_can_ca887_t4_k23_v4_world_record.om src/omsci_can_ca887_t4_k23_v4_world_record_publish.om \
    proofs/CanWorldRecordsW4.lean receipts/omega_inspector_can_ca887_t4_k23_v4_world_record_checks.md \
    paper/can_ca887_t4_k23_v4_world_record.omp paper/can_ca887_t4_k23_v4_world_record.tex paper/can_ca887_t4_k23_v4_world_record.pdf paper/can_ca887_t4_k23_v4_world_record.zenodo.json paper/can_ca887_t4_k23_v4_world_record.cff paper/can_ca887_t4_k23_v4_world_record.publication.json \
    src/omsci_labs_high_merit_n225_n226_world_records.om src/omsci_labs_high_merit_n225_n226_world_records_publish.om \
    proofs/LabsWorldRecordsW11.lean receipts/omega_inspector_labs_high_merit_n225_n226_world_records_checks.md \
    paper/labs_high_merit_n225_n226_world_records.omp paper/labs_high_merit_n225_n226_world_records.tex paper/labs_high_merit_n225_n226_world_records.pdf paper/labs_high_merit_n225_n226_world_records.zenodo.json paper/labs_high_merit_n225_n226_world_records.cff paper/labs_high_merit_n225_n226_world_records.publication.json \
    src/omsci_qls_six_maxcard_nonclassical_46_202.om src/omsci_qls_six_maxcard_nonclassical_46_202_publish.om \
    proofs/QuantumWorldRecordsW7.lean receipts/omega_inspector_qls_six_maxcard_nonclassical_46_202_checks.md \
    paper/qls_six_maxcard_nonclassical_46_202.omp paper/qls_six_maxcard_nonclassical_46_202.tex paper/qls_six_maxcard_nonclassical_46_202.pdf paper/qls_six_maxcard_nonclassical_46_202.zenodo.json paper/qls_six_maxcard_nonclassical_46_202.cff paper/qls_six_maxcard_nonclassical_46_202.publication.json \
    src/omsci_labs_n108_n118_direct_beats.om src/omsci_labs_n108_n118_direct_beats_publish.om \
    proofs/LabsWorldRecordsW10.lean receipts/omega_inspector_labs_n108_n118_direct_beats_checks.md \
    paper/labs_n108_n118_direct_beats.omp paper/labs_n108_n118_direct_beats.tex paper/labs_n108_n118_direct_beats.pdf paper/labs_n108_n118_direct_beats.zenodo.json paper/labs_n108_n118_direct_beats.cff paper/labs_n108_n118_direct_beats.publication.json \
    src/omsci_butson_hadamard_bh242_6_nonkronecker.om src/omsci_butson_hadamard_bh242_6_nonkronecker_publish.om \
    proofs/QuantumWorldRecordsW5.lean receipts/omega_inspector_butson_hadamard_bh242_6_nonkronecker_checks.md \
    paper/butson_hadamard_bh242_6_nonkronecker.omp paper/butson_hadamard_bh242_6_nonkronecker.tex paper/butson_hadamard_bh242_6_nonkronecker.pdf paper/butson_hadamard_bh242_6_nonkronecker.zenodo.json paper/butson_hadamard_bh242_6_nonkronecker.cff paper/butson_hadamard_bh242_6_nonkronecker.publication.json \
    src/omsci_qecc_252_228_5_and_general_bh_qls_laws.om src/omsci_qecc_252_228_5_and_general_bh_qls_laws_publish.om \
    proofs/QuantumQECC252W1.lean proofs/GeneralBH2CTheorem.lean receipts/omega_inspector_qecc_252_228_5_and_general_bh_qls_laws_checks.md \
    paper/qecc_252_228_5_and_general_bh_qls_laws.omp paper/qecc_252_228_5_and_general_bh_qls_laws.tex paper/qecc_252_228_5_and_general_bh_qls_laws.pdf paper/qecc_252_228_5_and_general_bh_qls_laws.zenodo.json paper/qecc_252_228_5_and_general_bh_qls_laws.cff paper/qecc_252_228_5_and_general_bh_qls_laws.publication.json \
    src/omsci_pte10_eisenstein_ideal_world_record.om src/omsci_pte10_eisenstein_ideal_world_record_publish.om \
    proofs/Wave1Pte10Eisenstein.lean receipts/omega_inspector_pte10_eisenstein_ideal_world_record_checks.md \
    paper/pte10_eisenstein_ideal_world_record.omp paper/pte10_eisenstein_ideal_world_record.tex paper/pte10_eisenstein_ideal_world_record.pdf paper/pte10_eisenstein_ideal_world_record.zenodo.json paper/pte10_eisenstein_ideal_world_record.cff paper/pte10_eisenstein_ideal_world_record.publication.json \
    src/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records.om src/omsci_can_ca335_k25_ca336_k26_t4_v3_world_records_publish.om \
    proofs/CanWorldRecordsW2b.lean proofs/CanWorldRecordsW3.lean receipts/omega_inspector_can_ca335_k25_ca336_k26_t4_v3_world_records_checks.md \
    paper/can_ca335_k25_ca336_k26_t4_v3_world_records.omp paper/can_ca335_k25_ca336_k26_t4_v3_world_records.tex paper/can_ca335_k25_ca336_k26_t4_v3_world_records.pdf paper/can_ca335_k25_ca336_k26_t4_v3_world_records.zenodo.json paper/can_ca335_k25_ca336_k26_t4_v3_world_records.cff paper/can_ca335_k25_ca336_k26_t4_v3_world_records.publication.json \
    src/omsci_qecc_252_210_7_d7_world_record.om src/omsci_qecc_252_210_7_d7_world_record_publish.om \
    proofs/QuantumQECC252D7W2.lean receipts/omega_inspector_qecc_252_210_7_d7_world_record_checks.md \
    paper/qecc_252_210_7_d7_world_record.omp paper/qecc_252_210_7_d7_world_record.tex paper/qecc_252_210_7_d7_world_record.pdf paper/qecc_252_210_7_d7_world_record.zenodo.json paper/qecc_252_210_7_d7_world_record.publication.json \
    src/omsci_anti_subtour_chain_wall.om src/omsci_anti_subtour_chain_wall_publish.om \
    proofs/AntiSubtourChainFixedPointLaw.lean receipts/omega_inspector_anti_subtour_chain_wall_checks.md \
    paper/anti_subtour_chain_wall.omp paper/anti_subtour_chain_wall.tex paper/anti_subtour_chain_wall.pdf paper/anti_subtour_chain_wall.zenodo.json paper/anti_subtour_chain_wall.cff paper/anti_subtour_chain_wall.publication.json \
    src/omsci_omega_strand_congruence.om src/omsci_omega_strand_congruence_publish.om \
    proofs/OmegaStrandCongruence.lean proofs/OmegaStrandCongruence.evp proofs/OmegaStrandCongruence.omev2 \
    proofs/OmegaStrandRepair.evp proofs/OmegaStrandRepair.omev2 experiments/strand_congruence/*.om \
    paper/omega_strand_congruence.omp paper/omega_strand_congruence.tex paper/omega_strand_congruence.pdf \
    paper/omega_strand_congruence.cff paper/omega_strand_congruence.zenodo.json \
    receipts/omega_inspector_omega_strand_congruence_checks.md receipts/strand_congruence/*.tsv \
    replication/strand_congruence/INPUTS.sha256 replication/strand_congruence/REPRODUCE.md \
    replication/strand_congruence/winners.u16le replication/strand_congruence/*.gz \
    > build/gate-SHA256SUMS.txt
)
# This gate covers a subset of the repository and can rebuild time-stamped
# PDFs. Keep its local checksums separate from the full release manifest.
(cd "$ROOT" && shasum -a 256 -c build/gate-SHA256SUMS.txt >/dev/null)
echo "OMSC01_FULL_GATE: PASS"
